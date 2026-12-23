import Mathlib

namespace Q473Plus.Norm1312

open Matrix

theorem tracePair {E : Type*} [Ring E] (m : ℕ)
    (adj : E → E)
    (A : E →+* Matrix (Fin (2*m)) (Fin (2*m)) ℤ)
    (R : E →+* Matrix (Fin (2*m)) (Fin (2*m)) ℝ)
    (faithful : Function.Injective R)
    (P Q : Matrix (Fin (2*m)) (Fin (2*m)) ℝ) (inv : Q * P = 1)
    (basis : ∀ x, R x = P * (A x).map (Int.cast : ℤ → ℝ) * Q)
    (orth : ∀ x, R (adj x) = (R x)ᵀ) :
    (∀ x y, trace (R (adj x) * R y) = (trace (A (adj x) * A y) : ℤ) • (1 : ℝ)) ∧
    (∀ x : E, x ≠ 0 → 0 < trace (R (adj x) * R x)) ∧
    trace (R (adj 1) * R 1) = (2 : ℝ) * m := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rw [← map_mul, ← map_mul, basis, Matrix.trace_mul_comm, ← mul_assoc, inv, one_mul]
    simp [Matrix.trace, Matrix.diag_apply]
  · intro x hx
    have exists_entry : ∃ i j, R x i j ≠ 0 := by
      by_contra! h
      apply hx
      apply faithful
      rw [map_zero]
      ext i j
      exact h i j
    obtain ⟨i, j, hij⟩ := exists_entry
    rw [orth]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    apply Finset.sum_pos' (fun a _ => Finset.sum_nonneg (fun b _ => mul_self_nonneg _))
    refine ⟨j, Finset.mem_univ _, ?_⟩
    apply Finset.sum_pos' (fun b _ => mul_self_nonneg _)
    exact ⟨i, Finset.mem_univ _, mul_self_pos.mpr hij⟩
  · rw [orth]
    simp [Matrix.trace]

end Q473Plus.Norm1312
