import Q473Plus.SpecOrbitCover
import Q473Plus.OneMarkingImages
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
def SpecChartFibres (P : ∀ i, (V₃ ≃+ T₃) → (F₃ → L) → (R i →ₐ[ℚ] L) → Prop)
    (family : ∀ x : ClosedFramePoint B₀ d, AbelianVariety x.field) : Prop :=
    ∀ (x : ClosedFramePoint B₀ d) (φ : x.field →ₐ[ℚ] K)
      (a : V₃ ≃+ T₃) (w : F₃ → L) (y : R x.chart →ₐ[ℚ] L),
      (∀ u, (∀ z, w (z*u) = w z) → u = 1) →
      P x.chart a w y →
      (IsScalarTower.toAlgHom ℚ K L).comp (φ.comp x.value) =
        y.comp (invariantAlgebra (σ x.chart)).val →
      let _ := φ.toRingHom.toAlgebra
      let V := AffineLifts (σ x.chart) (y.comp (invariantAlgebra (σ x.chart)).val)
      ∃ (X : Type) (_ : MulAction F₃ X) (_ : MulAction (Gal K) X)
        (p : X → V) (q : X → (family x).Points)
        (f : (V₃ → T₃) → (F₃ → L) → A.Points → X),
        (∀ (g : F₃) z, p (g • z) = g • p z) ∧
        SpecOrbitCover F₃ L q ∧
        (∀ (s : Gal K) z, q (s • z) = (show Gal x.field from residueRestriction x.field K s) • q z) ∧
        ∃ h : ∀ z, p (f a w z) = (⟨y,fun _ => rfl⟩ : V),
        Function.Bijective (fun z => (⟨f a w z,h z⟩ : {z // p z = (⟨y,fun _ => rfl⟩ : V)})) ∧
        (∀ z t, q (f a w (z+t)) = q (f a w z) + q (f a w t)) ∧
        (∀ (u : F₃) z, f (fun t => a (u.val *ᵥ t)) (fun t => w (t*u⁻¹)) z = u⁻¹ • f a w z) ∧
        ∀ (s : Gal K) z, f (fun t => specAction s ≫ (show geometricSpec K ⟶ torsionScheme A 3 1 from a t))
            (fun t => (show L ≃ₐ[K] L from s) (w t)) (s • z) = s • f a w z



theorem SpecChartFibres.toChart (P : ∀ i, (V₃ ≃+ T₃) → (F₃ → L) → (R i →ₐ[ℚ] L) → Prop)
    (family : ∀ x : ClosedFramePoint B₀ d, AbelianVariety x.field)
    (fib : SpecChartFibres A R σ P family) : ChartFibres A R σ P family := by
  intro x φ a w y free hy eq
  let _ := φ.toRingHom.toAlgebra
  obtain ⟨X,act,gal,p,q,f,hp,hq,rest⟩ := fib x φ a w y free hy eq
  exact ⟨X,act,gal,p,q,f,hp,hq.affine,rest⟩

variable [∀ i, Algebra.FiniteType ℚ (R i)]
local notation "B₁" => levelQuotient R σ
local notation "D₁" => levelRefinement R σ
def SpecLevelFamilyFibres
    (D : RegularRefinement (fun i => MvPolynomial F₃ (R i)) (fun i => polynomialAction (σ i))
      (fun _ => MvPolynomial.X)) (M : OneMarking A R σ)
    (family : ∀ x : ClosedFramePoint (fun i => (invariantAlgebra (D.action i) : Type)) d, AbelianVariety x.field) : Prop :=
  SpecChartFibres A D.ring D.action (fun i a w y =>
      (∀ t, y (algebraMap (MvPolynomial F₃ (R i.1)) _ (MvPolynomial.X t)) = w t) ∧
      (∃ (h : i.1 = M.i) (u : F₃), (∀ z, a z = M.base (u.val *ᵥ z)) ∧
        ∀ r, y (algebraMap (MvPolynomial F₃ (R i.1)) _ (MvPolynomial.C r)) =
          M.value (h ▸ σ i.1 u r))) family

set_option maxHeartbeats 2500000 in
theorem spec_marking_images (analytic : GeometricUniformisation)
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
    (moduli : ∀ {F : Type} [Field F] [NumberField F] (W : AbelianVariety F),
      W.dim = m → principal W → ∃ data : OneMarking W R σ, SpecLevelFamilyFibres W R σ (levelRefinement R σ) data family) :
    ∃ S : Set (Subgroup (Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])), S.Finite ∧
      ∀ (F : Type) [Field F] [NumberField F] (A : AbelianVariety F) (h : A.dim = g),
        Module.finrank ℚ F ≤ d →
        ∃ b : Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p],
          (allVarietyRep analytic p A h).range.map (MulAut.conj b).toMonoidHom ∈ S := by


  refine one_marking_images R σ analytic hm family dim lang charts principal zarhin ?_
  intro F field nf W hw hp
  obtain ⟨data,fib⟩ := moduli W hw hp
  exact ⟨data,SpecChartFibres.toChart W _ _ _ family fib⟩
end Q473Plus
