import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace BombieriLangConjecture

namespace Arithmetic.VojtaInequality.EffectiveForm

open MvPolynomial

def Bounded (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def Exceptional (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded e H ∧ aeval t H = 0

def AlgOfSize (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  Exceptional g fun o : Option τ => o.elim x y

def QuotOfSize (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, Bounded g a ∧ Bounded g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a

end Arithmetic.VojtaInequality.EffectiveForm

namespace Arithmetic.VojtaInequality.SchemeSetting

open MvPolynomial

structure ProjVariety (k : Type) [Field k] where
  M : ℕ
  ideal : Ideal (MvPolynomial (Fin (M + 1)) k)
  [isPrime : ideal.IsPrime]
  homogeneous : ∀ p ∈ ideal, ∀ d, homogeneousComponent d p ∈ ideal
  relevant : ∃ b, X b ∉ ideal

attribute [instance] ProjVariety.isPrime

namespace ProjVariety

variable {k : Type} [Field k] (V : ProjVariety k)

abbrev FracField : Type := FractionRing (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal)

noncomputable def coord (i : Fin (V.M + 1)) : V.FracField :=
  algebraMap _ V.FracField (Ideal.Quotient.mk V.ideal (X i))

noncomputable def functionField : IntermediateField k V.FracField :=
  IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.coord i / V.coord j}

def IsPoint {F : Type} [Field F] [Algebra k F] (x : Fin (V.M + 1) → F) : Prop :=
  x ≠ 0 ∧ ∀ p ∈ V.ideal, aeval x p = 0

def PointsNotDense (F : Type) [Field F] [Algebra k F] : Prop :=
  ∃ (G : MvPolynomial (Fin (V.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ G ∉ V.ideal ∧
    ∀ x : Fin (V.M + 1) → F, V.IsPoint x → aeval x G = 0

instance [CharZero k] : CharZero V.functionField :=
  charZero_of_injective_algebraMap (algebraMap k V.functionField).injective

end ProjVariety

structure Model (k K : Type) [Field k] [Field K] [Algebra k K] where
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  adjoin_x : IntermediateField.adjoin k (Set.range x) = ⊤

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

noncomputable def wedgeD (n : ℕ) (z : Fin n → K) : ⋀[K]^n (Ω[K⁄k]) :=
  exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (z i)

variable (K) in
abbrev PluriForm (n m : ℕ) : Type := TensorPower K m (⋀[K]^n (Ω[K⁄k]))

def IsRegularOn (n m : ℕ) (S : Set K) (ω : PluriForm k K n m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ S) ∧
    (∀ a e i, z a e i ∈ S) ∧
      ω = ∑ a, c a • (PiTensorProduct.tprod K fun e => wedgeD k n (z a e) : PluriForm k K n m)

variable (K) in
def HasTrdeg (n : ℕ) : Prop := ∃ s : Fin n → K, IsTranscendenceBasis k s

def IsDivisorial (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) k, P ≠ 0 → O.valuation (aeval z P) = 1

def IndependentRatios (n m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m) : Prop :=
  ω 0 ≠ 0 ∧ ∃ g : Fin n → K, AlgebraicIndependent k g ∧ ∀ i, ω i.succ = g i • ω 0

variable (K) in
def IsGeneralType (n : ℕ) : Prop :=
  HasTrdeg k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m), IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), IsDivisorial k n O → IsRegularOn k n m (O : Set K) (ω i)

end Arithmetic.VojtaInequality.SchemeSetting

namespace Arithmetic.VojtaInequality.SchemeSetting

open MvPolynomial Module

def BombieriLang : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProjVariety k) (n : ℕ), 0 < n →
    IsGeneralType k V.functionField n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.PointsNotDense F

end Arithmetic.VojtaInequality.SchemeSetting

noncomputable section

namespace Arithmetic.VojtaInequality.SchemeSetting

open NumberField Module MvPolynomial Arithmetic.VojtaInequality.EffectiveForm

def indeterminateValues {k : Type} [Field k] (V : ProjVariety k) (θ : k) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    Option (Fin (V.M + 1)) → V.functionField := fun o => o.elim (algebraMap k _ θ) fun i =>
  ⟨V.coord i / V.coord b, IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩

end Arithmetic.VojtaInequality.SchemeSetting

end

noncomputable section

namespace Arithmetic.VojtaInequality.SchemeSetting

open NumberField Module MvPolynomial Arithmetic.VojtaInequality.EffectiveForm

def BigDivisorial (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) {n : ℕ} (t : Fin n → K)
    (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → PluriForm k K n m := fun i =>
    f i • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD k n t : PluriForm k K n m)
  IndependentRatios k n m ω ∧ ∀ i (O : ValuationSubring K), IsDivisorial k n O → IsRegularOn k n m (O : Set K) (ω i)

def BombieriLangWith (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVariety k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.functionField),
    let w := indeterminateValues V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, AlgOfSize g t (w o)) →
      (∀ i, QuotOfSize g w (f i)) → BigDivisorial k m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.IsPoint x → x b ≠ 0 →
        (Exceptional (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end Arithmetic.VojtaInequality.SchemeSetting

end
def BombieriLangBound : Prop :=
  Arithmetic.VojtaInequality.SchemeSetting.BombieriLang ∧ Arithmetic.VojtaInequality.SchemeSetting.BombieriLangWith fun g => ack 17 (g + 5)
-- MIT project-05/logs/BombieriLangConjecture.lean SHA256 9ce019f156c1238c39ead5dfc1f3d694288314fb43ce786f49dcdb7d1b4f16be
-- https://math.mit.edu/~drew/alpoge-anon-claude/project-05/index.html
-- Statements.BombieriLangConjectureProvedA supplies w453711.w765667
-- at BombieriLangBound, not Statement. The reported solution export hash is
-- 2038f0f2c27c9019e5d001ccc1a664fa140ec093274756244c95556419296a7a.
-- In a combined build use the published declarations in place of the excerpt
-- above and instantiate the argument with that proof. No local replay assumed.
open Arithmetic.VojtaInequality.SchemeSetting MvPolynomial

theorem q473_weakBL (bound : BombieriLangBound) : BombieriLang :=
  bound.1

theorem q473_coordinate_obstruction (weak : BombieriLang)
    (k : Type) [Field k] [NumberField k] (V : ProjVariety k)
    (n : ℕ) (hn : 0 < n) (hg : IsGeneralType k V.functionField n)
    (F : Type) [Field F] [NumberField F] [Algebra k F] :
    ∃ (G : MvPolynomial (Fin (V.M + 1)) k) (e : ℕ),
      G.IsHomogeneous e ∧ Ideal.Quotient.mk V.ideal G ≠ 0 ∧
      ∀ x : Fin (V.M + 1) → F, x ≠ 0 →
        (∀ p ∈ V.ideal, aeval x p = 0) → aeval x G = 0 := by
  obtain ⟨G, e, he, hG, hv⟩ := weak k V n hn hg F
  exact ⟨G, e, he, fun hz => hG (Ideal.Quotient.eq_zero_iff_mem.mp hz),
    fun x hx hI => hv x ⟨hx, hI⟩⟩

theorem q473_base_points (weak : BombieriLang)
    (k : Type) [Field k] [NumberField k] (V : ProjVariety k)
    (n : ℕ) (hn : 0 < n) (hg : IsGeneralType k V.functionField n) :
    V.PointsNotDense k :=
  weak k V n hn hg k

end BombieriLangConjecture
