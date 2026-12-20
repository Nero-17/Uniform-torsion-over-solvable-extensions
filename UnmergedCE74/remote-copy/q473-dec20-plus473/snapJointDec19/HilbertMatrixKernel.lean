import Mathlib

namespace Q473Plus.Effect.Payload.HilbertBoundedCode

theorem matrix_kernel {L X J B : Type} [Field L] [Fintype J] [Fintype B]
    (S : Set X) (v : J → X → L) (b : B → X → L) (a : J → B → L)
    (ind : LinearIndependent L (fun j : B => fun x : S => b j x.val))
    (expand : ∀ i, ∀ x ∈ S, v i x = ∑ k, a i k * b k x)
    (c : J → L) (hc : ∀ x ∈ S, ∑ i, c i * v i x = 0) :
    ∀ k, ∑ i, c i * a i k = 0 := by
  apply (Fintype.linearIndependent_iff.mp ind) (fun k => ∑ i, c i * a i k)
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  have hx := hc x.val x.property
  simp only [fun i => expand i x.val x.property, Finset.mul_sum] at hx
  exact hx

end Q473Plus.Effect.Payload.HilbertBoundedCode
