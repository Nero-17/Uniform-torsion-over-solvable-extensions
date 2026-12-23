import Mathlib

namespace Q473.CE74.EndTransport1623

theorem coordinate_conjugacy {A B H L ι : Type*} [Ring A] [Ring B]
    [AddCommGroup H] [AddCommGroup L] [Fintype ι] [DecidableEq ι]
    (C : A ≃+* B) (v : H ≃ₗ[ℤ] L)
    (ρ : A →+* Module.End ℤ H) (σ : B →+* Module.End ℤ L)
    (h : ∀ f x, σ (C f) (v x) = v (ρ f x))
    (b : Module.Basis ι ℤ H) (c : Module.Basis ι ℤ L) :
    ∃ P Q : Matrix ι ι ℤ, P * Q = 1 ∧ Q * P = 1 ∧
      (∀ x, P.mulVec (b.repr x) = c.repr (v x)) ∧
      (∀ y, Q.mulVec (c.repr y) = b.repr (v.symm y)) ∧
      ∀ f, LinearMap.toMatrix c c (σ (C f)) =
        P * LinearMap.toMatrix b b (ρ f) * Q := by
  refine ⟨LinearMap.toMatrix b c v.toLinearMap,
    LinearMap.toMatrix c b v.symm.toLinearMap, ?_, ?_,
    LinearMap.toMatrix_mulVec_repr b c v.toLinearMap,
    LinearMap.toMatrix_mulVec_repr c b v.symm.toLinearMap, ?_⟩
  · have hv : v.toLinearMap.comp v.symm.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      exact v.apply_symm_apply
    rw [← LinearMap.toMatrix_comp c b c, hv, LinearMap.toMatrix_id]
  · have hv : v.symm.toLinearMap.comp v.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      exact v.symm_apply_apply
    rw [← LinearMap.toMatrix_comp b c b, hv, LinearMap.toMatrix_id]
  · intro f
    have eq : σ (C f) = (v.toLinearMap.comp (ρ f)).comp v.symm.toLinearMap := by
      apply LinearMap.ext
      intro y
      change σ (C f) y = v (ρ f (v.symm y))
      rw [← h, v.apply_symm_apply]
    rw [eq, LinearMap.toMatrix_comp c b c, LinearMap.toMatrix_comp b b c]

#print axioms coordinate_conjugacy
end Q473.CE74.EndTransport1623
