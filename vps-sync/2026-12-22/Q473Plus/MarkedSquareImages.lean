import Q473Plus.MarkedEquiv
import Q473Plus.MarkingTransport
open AlgebraicGeometry
open Q473Plus.Effect.KernelPoint Matrix CategoryTheory
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace Matrix
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
variable {g d : ℕ}

variable {p : ℕ} [Fact p.Prime]
local notation "QbarField" => AlgebraicClosure ℚ
local notation "QbaseField" => IntermediateField.adjoin ℚ (∅ : Set QbarField)
local notation "QmodelField" => (⊥ : IntermediateField QbaseField QbarField)


open Q473.DepthBridge

variable {K : Type} [Field K] [NumberField K] {m : ℕ} (A : AbelianVariety K)
local notation "V₃" => (Fin (2*m) → ZMod 3)
local notation "F₃" => Matrix.GeneralLinearGroup (Fin (2*m)) (ZMod 3)
local notation "T₃" => sections A 3 1 (geometricSpec K)
local notation "L" => AlgebraicClosure K
variable {J : Type} (R : J → Type) [∀ i, CommRing (R i)] [∀ i, Algebra ℚ (R i)]
    (σ : ∀ i, Matrix.GeneralLinearGroup (Fin (2*m)) (ZMod 3) →* (R i ≃ₐ[ℚ] R i))
local notation "B₀" => (fun i => (invariantAlgebra (σ i) : Type))
def MarkedChartSquares (P : ∀ i, (V₃ ≃+ T₃) → (F₃ → L) → (R i →ₐ[ℚ] L) → Prop)
    (family : ∀ x : ClosedFramePoint B₀ d, AbelianVariety x.field) : Prop :=
    ∀ (x : ClosedFramePoint B₀ d) (φ : x.field →ₐ[ℚ] K)
      (a : V₃ ≃+ T₃) (w : F₃ → L) (y : R x.chart →ₐ[ℚ] L),
      (∀ u, (∀ z, w (z*u) = w z) → u = 1) →
      P x.chart a w y →
      ∀ he : (IsScalarTower.toAlgHom ℚ K L).comp (φ.comp x.value) =
        y.comp (invariantAlgebra (σ x.chart)).val,
      let _ := φ.toRingHom.toAlgebra
      ∃ B : SchemeFamily (σ x.chart) x.value (family x),
        let D := B.model K
        let X := D.Upper
        letI := D.upper
        letI := D.galois
        let q := D.quotient
        ∃ M : MarkedPullback B y A,
        let e := M.equiv (fun r => DFunLike.congr_fun he r)
        let f := fun z => (e z).val
        (∀ z t, q (f (z+t)) = q (f z) + q (f t)) ∧
        ∀ (u : F₃) (s : Gal K),
          (∀ t, a (u.val *ᵥ t) = (specAction s ≫
            (show geometricSpec K ⟶ torsionScheme A 3 1 from a t))) →
          (∀ t, w (t*u⁻¹) = (show L ≃ₐ[K] L from s) (w t)) →
          ∀ z, u⁻¹ • f (s • z) = s • f z

set_option maxHeartbeats 1800000 in
theorem MarkedChartSquares.scheme
    (P : ∀ i, (V₃ ≃+ T₃) → (F₃ → L) → (R i →ₐ[ℚ] L) → Prop)
    (family : ∀ x : ClosedFramePoint B₀ d, AbelianVariety x.field)
    (fib : MarkedChartSquares A R σ P family) : SchemeChartFibres A R σ P family := by
  intro x φ a w y free hy eq
  let _ := φ.toRingHom.toAlgebra
  obtain ⟨B,M,add,transport⟩ := fib x φ a w y free hy eq
  let D := B.model K
  let _ := D.upper
  let _ := D.galois
  let e := M.equiv (fun r => DFunLike.congr_fun eq r)
  let f := fun z => (e z).val
  obtain ⟨F,hF,move,gal⟩ := marking_transport A a w f transport
  refine ⟨B,F,?_⟩
  dsimp only
  rw [hF]
  exact ⟨fun z => (e z).property,e.bijective,add,move,gal⟩
variable [∀ i, Algebra.FiniteType ℚ (R i)]
local notation "B₁" => levelQuotient R σ
def MarkedProjectedSquares (family : ∀ x : ClosedFramePoint B₁ d, AbelianVariety x.field)
    (S : Scheme) (chart : ∀ i, Spec (CommRingCat.of (R i)) ⟶ S) [∀ i, IsOpenImmersion (chart i)]
    (change : F₃ → (S ⟶ S))
    : Prop :=
    ∃ point : (V₃ ≃+ T₃) → (Spec (CommRingCat.of L) ⟶ S),
    (∀ (a : V₃ ≃+ T₃) (s : L ≃ₐ[K] L) (u : F₃),
      (∀ z, a (u.val *ᵥ z) = (specAction s ≫
        (show geometricSpec K ⟶ torsionScheme A 3 1 from a z))) →
      Spec.map (CommRingCat.ofHom s.toRingEquiv.toRingHom) ≫ point a = point a ≫ change u) ∧
    (∀ (a b : V₃ ≃+ T₃) (u : F₃), (∀ z, b z = a (u.val *ᵥ z)) →
      point b = point a ≫ change u) ∧
    let D := levelRefinement R σ
    MarkedChartSquares A D.ring D.action (fun i a w y =>
      (∀ t, y (algebraMap (MvPolynomial F₃ (R i.1)) _ (MvPolynomial.X t)) = w t) ∧
      Spec.map (CommRingCat.ofHom y.toRingHom) ≫
        Spec.map (CommRingCat.ofHom ((algebraMap (MvPolynomial F₃ (R i.1)) (D.ring i)).comp
          MvPolynomial.C)) ≫ chart i.1 = point a) family

set_option maxHeartbeats 2500000 in
theorem marked_square_images (analytic : GeometricUniformisation)
    (hm : m = 8*g)
    (family : ∀ x : ClosedFramePoint B₁ d, AbelianVariety x.field)
    (dim : ∀ x, (family x).dim = 8*g)
    (lang : Uniform)
    (charts : ∀ j : Fin (d+1), ∃ (I C : Type) (_ : DecidableEq I) (_ : Fintype I)
      (_ : TopologicalSpace C) (_ : TopologicalSpace.NoetherianSpace C)
      (cfg : {x : ClosedFramePoint B₁ d // Module.finrank ℚ x.field = j.val} → C),
      Cad.RationalModelCharts p I cfg (fun x =>
        (Cad.configurationRep x.val.field (residueEnumeration x.val.field x.property)
          ((zarhinAction analytic p (family x.val) (dim x.val)).comp (residueTransport x.val.field (residueClosure x.val.field)))).range) (∅ : Set QbarField) QmodelField)

    (principal : ∀ {F : Type} [Field F] [NumberField F], AbelianVariety F → Prop)
    (zarhin : ∀ i : BoundedVariety g d, ∃ (V : AbelianVariety i.K) (_ : V.dim = g)
      (P : BinaryProduct i.variety V) (W : FinitePower P.variety 4), principal W.variety)
    (S : Scheme) (chart : ∀ i, Spec (CommRingCat.of (R i)) ⟶ S) [∀ i, IsOpenImmersion (chart i)]
    (change : F₃ → (S ⟶ S))
    (compatible : ∀ i u, Spec.map (CommRingCat.ofHom (σ i u).toRingEquiv.toRingHom) ≫
      chart i = chart i ≫ change u)
    (cover : ∀ z : S, ∃ i, z ∈ Set.range (chart i))
    (moduli : ∀ {F : Type} [Field F] [NumberField F] (W : AbelianVariety F),
      W.dim = m → principal W → MarkedProjectedSquares W R σ family S chart change) :
    ∃ S : Set (Subgroup (Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])), S.Finite ∧
      ∀ (F : Type) [Field F] [NumberField F] (A : AbelianVariety F) (h : A.dim = g),
        Module.finrank ℚ F ≤ d →
        ∃ b : Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p],
          (allVarietyRep analytic p A h).range.map (MulAut.conj b).toMonoidHom ∈ S := by


  refine scheme_quotient_images R σ analytic hm family dim lang charts principal zarhin S chart change compatible cover ?_
  intro F field nf W hw hp
  obtain ⟨point,natural,transport,fib⟩ := moduli W hw hp
  exact ⟨point,natural,transport,MarkedChartSquares.scheme W _ _ _ family fib⟩
end Q473Plus
