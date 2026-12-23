import Mathlib

namespace Q473.CE74.Hilbert2574
open Polynomial

/-- The two lower dimensional correction terms allow a common subsheaf
comparison. Coefficient at the ambient dimension includes generic rank zero. -/
theorem generic_rank_coeff (d rank : ℕ) (intersection : ℚ)
    (base sheaf leftError rightError : Polynomial ℚ)
    (comparison : sheaf + leftError = rank • base + rightError)
    (lowLeft : leftError.degree < (d : WithBot ℕ))
    (lowRight : rightError.degree < (d : WithBot ℕ))
    (degreeFormula : base.coeff d = intersection / (d.factorial : ℚ)) :
    sheaf.coeff d = (rank : ℚ) * intersection / (d.factorial : ℚ) := by
  have coeffNat (n : ℕ) : (n • base).coeff d = (n : ℚ) * base.coeff d := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, coeff_add, ih, Nat.cast_succ, add_mul, one_mul]
  have h := congrArg (fun p : Polynomial ℚ => p.coeff d) comparison
  change (sheaf + leftError).coeff d = (rank • base + rightError).coeff d at h
  rw [coeff_add, coeff_add, coeff_eq_zero_of_degree_lt lowLeft,
    coeff_eq_zero_of_degree_lt lowRight, add_zero, add_zero, coeffNat,
    degreeFormula, ← mul_div_assoc] at h
  exact h

end Q473.CE74.Hilbert2574
