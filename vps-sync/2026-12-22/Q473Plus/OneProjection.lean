import Q473Plus.OneMarking
import Q473Plus.ProjectedMarking
open Q473Plus.Effect.KernelPoint Matrix CategoryTheory
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety Q473.DepthBridge
namespace Q473Plus
open MvPolynomial
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {A : AbelianVariety K}
local notation "V₃" => (Fin (2*m) → ZMod 3)
local notation "F₃" => Matrix.GeneralLinearGroup (Fin (2*m)) (ZMod 3)
local notation "T₃" => sections A 3 1 (geometricSpec K)
local notation "L" => AlgebraicClosure K
variable {J : Type} {R : J → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℚ (R i)]
    {σ : ∀ i, Matrix.GeneralLinearGroup (Fin (2*m)) (ZMod 3) →* (R i ≃ₐ[ℚ] R i)}
set_option maxHeartbeats 1500000 in
theorem OneMarking.read (M : OneMarking A R σ) (i : J) (a : V₃ ≃+ T₃) (w : F₃ → L)
    {f : MvPolynomial F₃ (R i)} (y : Localization.Away f →ₐ[ℚ] L)
    (hy : ∀ r, y r = Cad.localEvaluation f (Cad.polynomialValue (M.allFrames.eval i a) w) r) :
    (∀ t, y (algebraMap (MvPolynomial F₃ (R i)) _ (X t)) = w t) ∧
    ∃ (h : i = M.i) (u : F₃), (∀ z, a z = M.base (u.val *ᵥ z)) ∧
      ∀ r, y (algebraMap (MvPolynomial F₃ (R i)) _ (C r)) = M.value (h ▸ σ i u r) := by
  classical
  obtain ⟨hc,hx⟩ := Cad.local_product_coordinates y hy
  refine ⟨hx,?_⟩
  have eq : i = M.i := by
    by_contra hn
    have e := hc 1
    simp [allFrames,hn] at e
  subst i
  let orbit (g : F₃) (z : V₃) := M.base (g.val *ᵥ z)
  have inj : Function.Injective orbit := by
    intro g h eq
    exact Units.ext (Matrix.ext_of_mulVec_single fun i => M.base.injective (congrFun eq _))
  obtain ⟨j,hj⟩ := marking_torsor M.base.symm
  have ha : orbit (j a) = ⇑a := funext fun z => by unfold orbit; rw [hj,M.base.apply_symm_apply]
  refine ⟨rfl,j a,fun z => (congrFun ha z).symm,?_⟩
  intro r
  rw [hc]
  have h : Function.invFun orbit a = j a := by rw [← ha]; exact Function.leftInverse_invFun inj _
  simp only [allFrames,dite_eq_left]
  change M.value (σ M.i (Function.invFun orbit a) r) = _
  rw [h]
end Q473Plus
