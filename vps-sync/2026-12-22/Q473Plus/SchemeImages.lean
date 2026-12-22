import Q473Plus.FamilyProjection
import Q473Plus.ActualQuotientImages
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
def SchemeChartFibres (P : ∀ i, (V₃ ≃+ T₃) → (F₃ → L) → (R i →ₐ[ℚ] L) → Prop)
    (family : ∀ x : ClosedFramePoint B₀ d, AbelianVariety x.field) : Prop :=
    ∀ (x : ClosedFramePoint B₀ d) (φ : x.field →ₐ[ℚ] K)
      (a : V₃ ≃+ T₃) (w : F₃ → L) (y : R x.chart →ₐ[ℚ] L),
      (∀ u, (∀ z, w (z*u) = w z) → u = 1) →
      P x.chart a w y →
      (IsScalarTower.toAlgHom ℚ K L).comp (φ.comp x.value) =
        y.comp (invariantAlgebra (σ x.chart)).val →
      let _ := φ.toRingHom.toAlgebra
      let V := AffineLifts (σ x.chart) (y.comp (invariantAlgebra (σ x.chart)).val)
      ∃ B : SchemeFamily (σ x.chart) x.value (family x),
        let D := B.model K
        let X := D.Upper
        letI := D.upper
        letI := D.galois
        let q := D.quotient
        ∃ (f : (V₃ → T₃) → (F₃ → L) → A.Points → X),
        ∃ h : ∀ z, (f a w z).val ≫ B.p = specPointEquiv _ _ y,
        Function.Bijective (fun z => (⟨f a w z,h z⟩ : {z : X // z.val ≫ B.p = specPointEquiv _ _ y})) ∧
        (∀ z t, q (f a w (z+t)) = q (f a w z) + q (f a w t)) ∧
        (∀ (u : F₃) z, f (fun t => a (u.val *ᵥ t)) (fun t => w (t*u⁻¹)) z = u⁻¹ • f a w z) ∧
        ∀ (s : Gal K) z, f (fun t => specAction s ≫ (show geometricSpec K ⟶ torsionScheme A 3 1 from a t))
            (fun t => (show L ≃ₐ[K] L from s) (w t)) (s • z) = s • f a w z



theorem SchemeChartFibres.actual
    (P : ∀ i, (V₃ ≃+ T₃) → (F₃ → L) → (R i →ₐ[ℚ] L) → Prop)
    (family : ∀ x : ClosedFramePoint B₀ d, AbelianVariety x.field)
    (fib : SchemeChartFibres A R σ P family) : ActualChartFibres A R σ P family := by
  intro x φ a w y free hy eq
  let _ := φ.toRingHom.toAlgebra
  obtain ⟨B,f,h,hb,rest⟩ := fib x φ a w y free hy eq
  have compat : ∀ r : invariantAlgebra (σ x.chart),
      algebraMap K L (algebraMap x.field K (x.value r)) = y r.val :=
    fun r => DFunLike.congr_fun eq r
  refine ⟨B.model K,B.projection y compat,f,B.projection_move y compat,
    fun z => (B.projection_eq y compat _).mpr (h z),?_,rest⟩
  let e := Equiv.subtypeEquivRight (fun z => (B.projection_eq y compat z).symm)
  exact e.bijective.comp hb
variable [∀ i, Algebra.FiniteType ℚ (R i)]
local notation "B₁" => levelQuotient R σ
def SchemeProjectedFibres (family : ∀ x : ClosedFramePoint B₁ d, AbelianVariety x.field)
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
    SchemeChartFibres A D.ring D.action (fun i a w y =>
      (∀ t, y (algebraMap (MvPolynomial F₃ (R i.1)) _ (MvPolynomial.X t)) = w t) ∧
      Spec.map (CommRingCat.ofHom y.toRingHom) ≫
        Spec.map (CommRingCat.ofHom ((algebraMap (MvPolynomial F₃ (R i.1)) (D.ring i)).comp
          MvPolynomial.C)) ≫ chart i.1 = point a) family

set_option maxHeartbeats 2500000 in
theorem scheme_quotient_images (analytic : GeometricUniformisation)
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
      W.dim = m → principal W → SchemeProjectedFibres W R σ family S chart change) :
    ∃ S : Set (Subgroup (Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])), S.Finite ∧
      ∀ (F : Type) [Field F] [NumberField F] (A : AbelianVariety F) (h : A.dim = g),
        Module.finrank ℚ F ≤ d →
        ∃ b : Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p],
          (allVarietyRep analytic p A h).range.map (MulAut.conj b).toMonoidHom ∈ S := by


  refine actual_quotient_images R σ analytic hm family dim lang charts principal zarhin S chart change compatible cover ?_
  intro F field nf W hw hp
  obtain ⟨point,natural,transport,fib⟩ := moduli W hw hp
  exact ⟨point,natural,transport,SchemeChartFibres.actual W _ _ _ family fib⟩
end Q473Plus
