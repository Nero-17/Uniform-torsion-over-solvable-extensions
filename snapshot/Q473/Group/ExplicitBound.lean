import Mathlib
import Q473.Group.SolvableLine

namespace Q473.GroupTheory

/-- The scalar branch already dominates every step of the weight-space recursion. -/
theorem solvableLineBound_eq (n : ℕ) :
    solvableLineBound n = n^2 * (n^2).factorial := by
  induction n with
  | zero => simp [solvableLineBound]
  | succ n ih =>
    rw [solvableLineBound, ih]
    apply max_eq_left
    have hstep : n + 1 ≤ n^2 + 1 := by cases n <;> nlinarith
    have hsquare : n^2 + 1 ≤ (n+1)^2 := by nlinarith
    calc
      (n+1) * (n^2 * (n^2).factorial) = n^2 * ((n+1) * (n^2).factorial) := by
        rw [mul_left_comm]
      _ ≤ (n+1)^2 * ((n^2 + 1) * (n^2).factorial) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hstep)
      _ ≤ (n+1)^2 * ((n+1)^2).factorial := by
        rw [← Nat.factorial_succ]
        exact Nat.mul_le_mul_left _ (Nat.factorial_le hsquare)
    exact le_rfl

end Q473.GroupTheory
