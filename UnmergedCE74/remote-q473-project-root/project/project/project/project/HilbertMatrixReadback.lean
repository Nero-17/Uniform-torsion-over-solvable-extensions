import HilbertMatrixKernel
import HilbertMatrixEval
namespace Q473Plus.Effect.Payload.HilbertBoundedCode
theorem matrix_readback {L X J B : Type} [Field L] [Fintype J] [Fintype B]
    (S : Set X) (v : J → X → L) (b : B → X → L) (a : J → B → L)
    (ind : LinearIndependent L (fun j : B => fun x : S => b j x.val))
    (expand : ∀ i, ∀ x ∈ S, v i x = ∑ k, a i k * b k x)
    (cut : ∀ x, x ∉ S → ∃ c : J → L, (∀ y ∈ S, ∑ i, c i * v i y = 0) ∧
      ∑ i, c i * v i x ≠ 0) :
    {x | ∀ i, v i x = ∑ k, a i k * b k x} = S := by
  ext x
  constructor
  · intro hx
    by_contra h
    obtain ⟨c, hc, hn⟩ := cut x h
    exact hn (matrix_eval (fun i => v i x) (fun k => b k x) a hx c
      (matrix_kernel S v b a ind expand c hc))
  · exact fun hx i => expand i x hx

#print axioms matrix_readback
end Q473Plus.Effect.Payload.HilbertBoundedCode
