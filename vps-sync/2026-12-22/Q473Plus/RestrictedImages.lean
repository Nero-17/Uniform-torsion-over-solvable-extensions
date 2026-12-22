import Q473Plus.RestrictedOrbit
import Q473Plus.ProjectedImages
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
def RestrictedChartFibres (P : ∀ i, (V₃ ≃+ T₃) → (F₃ → L) → (R i →ₐ[ℚ] L) → Prop)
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
        RestrictedOrbit F₃ L q ∧
        (∀ (s : Gal K) z, q (s • z) = (show Gal x.field from residueRestriction x.field K s) • q z) ∧
        ∃ h : ∀ z, p (f a w z) = (⟨y,fun _ => rfl⟩ : V),
        Function.Bijective (fun z => (⟨f a w z,h z⟩ : {z // p z = (⟨y,fun _ => rfl⟩ : V)})) ∧
        (∀ z t, q (f a w (z+t)) = q (f a w z) + q (f a w t)) ∧
        (∀ (u : F₃) z, f (fun t => a (u.val *ᵥ t)) (fun t => w (t*u⁻¹)) z = u⁻¹ • f a w z) ∧
        ∀ (s : Gal K) z, f (fun t => specAction s ≫ (show geometricSpec K ⟶ torsionScheme A 3 1 from a t))
            (fun t => (show L ≃ₐ[K] L from s) (w t)) (s • z) = s • f a w z



theorem RestrictedChartFibres.affine (M : MarkedAffineData A R σ)
    (P : ∀ i, (V₃ ≃+ T₃) → (F₃ → L) → (R i →ₐ[ℚ] L) → Prop)
    (read : ∀ i (a : V₃ ≃+ T₃) w (y : R i →ₐ[ℚ] L), (∀ r, y r = M.eval i a w r) → P i a w y)
    (family : ∀ x : ClosedFramePoint B₀ d, AbelianVariety x.field)
    (fib : RestrictedChartFibres A R σ P family) :
    MarkedFamilyFibres A R σ M family := by
  intro x φ a w y free hy eq
  let _ := φ.toRingHom.toAlgebra
  obtain ⟨X,act,gal,p,q,f,hp,hr,rest⟩ := fib x φ a w y free (read x.chart a w y hy) eq
  obtain ⟨sur,orb⟩ := hr.orbit
  exact ⟨X,act,gal,p,q,f,hp,sur,orb,rest⟩

theorem RestrictedChartFibres.mono
    (P Q : ∀ i, (V₃ ≃+ T₃) → (F₃ → L) → (R i →ₐ[ℚ] L) → Prop)
    (family : ∀ x : ClosedFramePoint B₀ d, AbelianVariety x.field)
    (fib : RestrictedChartFibres A R σ P family)
    (le : ∀ i a w y, Q i a w y → P i a w y) : RestrictedChartFibres A R σ Q family := by
  intro x φ a w y free hy eq
  exact fib x φ a w y free (le _ _ _ _ hy) eq

variable [∀ i, Algebra.FiniteType ℚ (R i)]
local notation "B₁" => levelQuotient R σ
def RestrictedLevelFibres
    (D : RegularRefinement (fun i => MvPolynomial F₃ (R i)) (fun i => polynomialAction (σ i))
      (fun _ => MvPolynomial.X)) (M : OneMarking A R σ)
    (family : ∀ x : ClosedFramePoint (fun i => (invariantAlgebra (D.action i) : Type)) d, AbelianVariety x.field) : Prop :=
  RestrictedChartFibres A D.ring D.action (fun i a w y =>
      (∀ t, y (algebraMap (MvPolynomial F₃ (R i.1)) _ (MvPolynomial.X t)) = w t) ∧
      (∃ (h : i.1 = M.i) (u : F₃), (∀ z, a z = M.base (u.val *ᵥ z)) ∧
        ∀ r, y (algebraMap (MvPolynomial F₃ (R i.1)) _ (MvPolynomial.C r)) =
          M.value (h ▸ σ i.1 u r))) family

set_option maxHeartbeats 1000000 in
theorem RestrictedLevelFibres.affine
    (D : RegularRefinement (fun i => MvPolynomial F₃ (R i)) (fun i => polynomialAction (σ i))
      (fun _ => MvPolynomial.X)) (M : OneMarking A R σ)
    (family : ∀ x : ClosedFramePoint (fun i => (invariantAlgebra (D.action i) : Type)) d, AbelianVariety x.field)
    (fib : RestrictedLevelFibres A R σ D M family) :
    MarkedFamilyFibres A D.ring D.action (M.allFrames.freeProduct D) family := by
  unfold RestrictedLevelFibres at fib
  refine RestrictedChartFibres.affine A D.ring D.action (M.allFrames.freeProduct D) _ ?_ family fib
  intro i a w y hy
  exact M.read i.1 a w (f := D.f i.1 i.2) y hy
def RestrictedProjectedFibres (family : ∀ x : ClosedFramePoint B₁ d, AbelianVariety x.field)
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
    RestrictedChartFibres A D.ring D.action (fun i a w y =>
      (∀ t, y (algebraMap (MvPolynomial F₃ (R i.1)) _ (MvPolynomial.X t)) = w t) ∧
      Spec.map (CommRingCat.ofHom y.toRingHom) ≫
        Spec.map (CommRingCat.ofHom ((algebraMap (MvPolynomial F₃ (R i.1)) (D.ring i)).comp
          MvPolynomial.C)) ≫ chart i.1 = point a) family

set_option maxHeartbeats 2500000 in
theorem restricted_images (analytic : GeometricUniformisation)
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
      W.dim = m → principal W → RestrictedProjectedFibres W R σ family S chart change) :
    ∃ S : Set (Subgroup (Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])), S.Finite ∧
      ∀ (F : Type) [Field F] [NumberField F] (A : AbelianVariety F) (h : A.dim = g),
        Module.finrank ℚ F ≤ d →
        ∃ b : Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p],
          (allVarietyRep analytic p A h).range.map (MulAut.conj b).toMonoidHom ∈ S := by


  refine quotient_integral_images R σ analytic hm family dim lang charts principal zarhin ?_
  intro F field nf W hw hp
  obtain ⟨point,natural,transport,fib⟩ := moduli W hw hp
  obtain ⟨M,hM⟩ := marked_point_of_atlas W R σ analytic hw S chart change compatible point cover natural
  refine ⟨M.allFrames,RestrictedLevelFibres.affine W R σ (levelRefinement R σ) M family ?_⟩
  unfold RestrictedLevelFibres
  refine RestrictedChartFibres.mono W _ _ _ _ family fib ?_
  rintro i a w y ⟨hx,h,u,ha,hc⟩
  refine ⟨hx,?_⟩
  rw [transport M.base a u ha,← hM]
  exact atlas_projection (σ := σ) chart change compatible M.value u h
    ((algebraMap (MvPolynomial _ _) _).comp MvPolynomial.C) y.toRingHom hc
end Q473Plus

