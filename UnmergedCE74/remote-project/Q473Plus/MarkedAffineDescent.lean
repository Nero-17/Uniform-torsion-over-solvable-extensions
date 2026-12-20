import Q473Plus.InvariantFinite
import Q473Plus.ClosedPointFixed
import Q473Plus.GeometricIntegralImages
open Q473Plus.Effect.KernelPoint Matrix CategoryTheory
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety Q473.DepthBridge
namespace Q473Plus
variable {K : Type} [Field K] [NumberField K] {m d : ℕ} (A : AbelianVariety K)
local notation "V₃" => (Fin (2*m) → ZMod 3)
local notation "F₃" => Matrix.GeneralLinearGroup (Fin (2*m)) (ZMod 3)
local notation "T₃" => sections A 3 1 (geometricSpec K)
local notation "L" => AlgebraicClosure K
variable {J : Type} (R : J → Type) [∀ i, CommRing (R i)] [∀ i, Algebra ℚ (R i)]
    (σ : ∀ i, Matrix.GeneralLinearGroup (Fin (2*m)) (ZMod 3) →* (R i ≃ₐ[ℚ] R i))
local notation "B₀" => (fun i => (invariantAlgebra (σ i) : Type))

structure MarkedAffineData where
  eval : ∀ i, (V₃ → T₃) → (F₃ → L) → R i → L
  cover : ∀ (a : V₃ ≃+ T₃) (w : F₃ → L),
    (∀ u, (∀ x, w (x*u) = w x) → u = 1) →
    ∃ (i : J) (y : R i →ₐ[ℚ] L), ∀ r, y r = eval i a w r
  conjugate : ∀ (i : J) (a : V₃ ≃+ T₃) (w : F₃ → L) (s : L ≃ₐ[K] L) r,
    s (eval i a w r) = eval i (fun z => specAction s ≫
      (show geometricSpec K ⟶ torsionScheme A 3 1 from a z)) (fun x => s (w x)) r
  reframe : ∀ (i : J) (a : V₃ ≃+ T₃) (w : F₃ → L) (u : F₃) r,
    eval i (fun z => a (u.val *ᵥ z)) (fun x => w (x*u⁻¹)) r = eval i a w (σ i u r)

set_option maxHeartbeats 2000000 in
theorem marked_affine_descent (analytic : GeometricUniformisation) (dim : A.dim = m)
    (bound : Module.finrank ℚ K ≤ d) (data : MarkedAffineData A R σ)
    (family : ∀ x : ClosedFramePoint B₀ d, AbelianVariety x.field)
    (triv : ∀ (x : ClosedFramePoint B₀ d) (φ : x.field →ₐ[ℚ] K)
      (a : V₃ ≃+ T₃) (w : F₃ → L) (y : R x.chart →ₐ[ℚ] L),
      (∀ u, (∀ z, w (z*u) = w z) → u = 1) →
      (∀ r, y r = data.eval x.chart a w r) →
      (IsScalarTower.toAlgHom ℚ K L).comp (φ.comp x.value) =
        y.comp (invariantAlgebra (σ x.chart)).val →
      let _ := φ.toRingHom.toAlgebra
      ∃ e : (V₃ → T₃) → (F₃ → L) → A.Points ≃+ (family x).Points,
        (∀ u : F₃, e (fun z => a (u.val *ᵥ z)) (fun z => w (z*u⁻¹)) = e a w) ∧
        ∀ (s : Gal K) z,
          e (fun t => specAction s ≫ (show geometricSpec K ⟶ torsionScheme A 3 1 from a t))
            (fun t => (show L ≃ₐ[K] L from s) (w t)) (s • z) =
          (show Gal x.field from residueRestriction x.field K s) • e a w z) :
    ∃ (x : ClosedFramePoint B₀ d) (_ : Algebra x.field K)
      (e : A.Points ≃+ (family x).Points), ∀ (s : Gal K) z,
      e (s • z) = (show Gal x.field from residueRestriction x.field K s) • e z := by
  obtain ⟨a,w,free,stable⟩ := stable_frame_orbit A analytic dim
  obtain ⟨i,y,hy⟩ := data.cover a w free
  let v := y.comp (invariantAlgebra (σ i)).val
  have fixed (s : L ≃ₐ[K] L) (b : invariantAlgebra (σ i)) : s (v b) = v b := by
    obtain ⟨u,⟨ha,hw⟩,_⟩ := stable s
    change s (y b.val) = y b.val
    rw [hy,data.conjugate,← funext ha,funext hw,data.reframe,b.property u]
  obtain ⟨x,φ,h,eq⟩ := closed_point_of_fixed (B := B₀) bound i v fixed
  subst i
  obtain ⟨e,inv,gal⟩ := triv x φ a w y free hy eq
  refine ⟨x,φ.toRingHom.toAlgebra,e a w,?_⟩
  intro s z
  obtain ⟨u,⟨ha,hw⟩,_⟩ := stable s
  have h := gal s z
  rw [← funext ha,funext hw,inv] at h
  exact h
end Q473Plus
