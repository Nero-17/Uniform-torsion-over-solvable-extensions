import SearchLift19Wide
namespace Q473Plus.Effect.FiniteProof
open Polynomial
theorem branchScale101 {K : Type} [Field K] (P : Polynomial K) (a b : K)
    (ne : b ≠ 0) (root : P.eval (a / b) = 0) :
    ∃ Q : Polynomial K, C b * P = (C b * X - C a) * Q := by
  obtain ⟨Q,h⟩ := (dvd_iff_isRoot.mpr (show P.IsRoot (a / b) from root))
  refine ⟨Q,?_⟩
  rw [h,← mul_assoc,mul_sub,← map_mul, mul_comm b (a / b),div_mul_cancel₀ _ ne]

#print axioms branchScale101
end Q473Plus.Effect.FiniteProof
