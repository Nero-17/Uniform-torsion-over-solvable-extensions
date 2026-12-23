import Mathlib

theorem divisibleImageIffReductionMem17961
    {R M N A B : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (ℓ : R) (n : ℕ) (q : M →ₗ[R] N) (qn : A →ₗ[R] B)
    (u : (M ⧸ LinearMap.range (ℓ ^ n • (LinearMap.id : M →ₗ[R] M))) ≃ₗ[R] A)
    (w : (N ⧸ LinearMap.range (ℓ ^ n • (LinearMap.id : N →ₗ[R] N))) ≃ₗ[R] B)
    (W : Submodule R A) (hker : LinearMap.ker qn = W)
    (square : ∀ x, qn (u (Submodule.Quotient.mk x)) =
      w (Submodule.Quotient.mk (q x))) (v : M) :
    (∃ y : N, ℓ ^ n • y = q v) ↔ u (Submodule.Quotient.mk v) ∈ W := by
  rw [← hker, LinearMap.mem_ker, square, map_eq_zero_iff w w.injective,
    Submodule.Quotient.mk_eq_zero]
  rfl
