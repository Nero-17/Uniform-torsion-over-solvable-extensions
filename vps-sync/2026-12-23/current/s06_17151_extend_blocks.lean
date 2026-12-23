import Mathlib

open scoped TensorProduct

theorem extend_blocks_17151 {I C R : Type*} [Fintype I] [DecidableEq I]
    [Ring R] [Algebra ℚ R] (k : Type*) [Field k] [CharZero k]
    (l : I → C) (ρ : R →ₐ[ℚ] Matrix I I ℚ)
    (h : ∀ r i j, l i ≠ l j → ρ r i j = 0) :
    ∃ Φ : k ⊗[ℚ] R →ₐ[k] Matrix I I k,
      (∀ (a : k) (r : R) (i j : I),
        Φ (a ⊗ₜ[ℚ] r) i j = a * algebraMap ℚ k (ρ r i j)) ∧
      (∀ z i j, l i ≠ l j → Φ z i j = 0) := by
  let f : Matrix I I ℚ →ₐ[ℚ] Matrix I I k := (Algebra.ofId ℚ k).mapMatrix
  let Φ := AlgHom.liftEquiv ℚ k R (Matrix I I k) (f.comp ρ)
  have pure (a : k) (r : R) (i j : I) :
      Φ (a ⊗ₜ[ℚ] r) i j = a * algebraMap ℚ k (ρ r i j) := by
    rfl
  refine ⟨Φ, pure, ?_⟩
  intro z i j hij
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, Matrix.zero_apply]
  | tmul a r => rw [pure, h r i j hij, map_zero, mul_zero]
  | add x y hx hy => rw [map_add, Matrix.add_apply, hx, hy, add_zero]
