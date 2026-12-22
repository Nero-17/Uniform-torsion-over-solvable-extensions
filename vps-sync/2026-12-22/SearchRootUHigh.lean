import SearchRootUnivariate
namespace Q473Plus.Effect.FiniteProof.Extend19
open Polynomial
variable {ι K : Type} [Field K]
def highU : UCode ι → ℕ
  | [] => 0
  | (n, _) :: s => max (n + 1) (highU s)

theorem evalU_degree_lt (c : ℕ → K) (u : UCode ι) :
    (evalU c u).degree < (highU u : WithBot ℕ) := by
  induction u with
  | nil => simp [evalU, highU]
  | cons q s ih =>
    obtain ⟨n, p⟩ := q
    rw [evalU, highU]
    apply lt_of_le_of_lt (degree_add_le _ _)
    apply max_lt
    · apply lt_of_le_of_lt (degree_mul_le _ _)
      refine lt_of_le_of_lt (add_le_add (degree_C_le) (le_refl _)) ?_
      rw [zero_add,degree_X_pow]
      exact WithBot.coe_lt_coe.mpr
        (lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _))
    · exact lt_of_lt_of_le ih (WithBot.coe_le_coe.mpr (le_max_right _ _))

#print axioms evalU_degree_lt
end Q473Plus.Effect.FiniteProof.Extend19
