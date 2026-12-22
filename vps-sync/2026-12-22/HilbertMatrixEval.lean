import Mathlib

namespace Q473Plus.Effect.Payload.HilbertBoundedCode

theorem matrix_eval {L J B : Type} [Field L] [Fintype J] [Fintype B]
    (v : J → L) (b : B → L) (a : J → B → L)
    (expand : ∀ i, v i = ∑ k, a i k * b k) (c : J → L)
    (hc : ∀ k, ∑ i, c i * a i k = 0) : ∑ i, c i * v i = 0 := by
  simp only [expand, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hc, zero_mul, Finset.sum_const_zero]

end Q473Plus.Effect.Payload.HilbertBoundedCode
