import Mathlib

namespace Q473.RegularTrace1506

variable {A I : Type*} [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]
  [Fintype I] [DecidableEq I]

/-- Entries of the regular trace pairing from the multiplication table,
with the output coordinate in the last slot. -/
theorem regtrace_formula (b : Module.Basis I ℚ A) (c : I → I → I → ℚ)
    (hc : ∀ i j k, b.repr (b i * b j) k = c i j k) (i j : I) :
    LinearMap.trace ℚ A (LinearMap.mul ℚ A (b i * b j)) =
      ∑ k, ∑ l, c j k l * c i l k := by
  rw [LinearMap.trace_eq_matrix_trace ℚ b]
  change (∑ k, LinearMap.toMatrix b b (LinearMap.mul ℚ A (b i * b j)) k k) = _
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.toMatrix_apply]
  change b.coord k ((b i * b j) * b k) = _
  rw [mul_assoc, ← b.sum_repr (b j * b k)]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul, hc j k l]
  exact congrArg (fun x : ℚ => c j k l * x) (hc i l k)

#print axioms regtrace_formula
end Q473.RegularTrace1506
