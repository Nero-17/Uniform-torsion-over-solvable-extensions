import Mathlib

namespace Q473.CE74.Power1923

theorem bounds (K E : Type*) [Field K] [Field E]
    [Algebra ℚ K] [Algebra K E] [Algebra ℚ E] [IsScalarTower ℚ K E]
    [FiniteDimensional ℚ K] [FiniteDimensional K E]
    (g r d : ℕ) (J dimPower : ℕ → ℕ)
    (zeroDim : dimPower 0 = 0)
    (addDim : ∀ n, dimPower (n + 1) = dimPower n + g)
    (hr : r ≤ 2 * g) (hK : Module.finrank ℚ K ≤ d)
    (hE : Module.finrank K E ≤ J (2 * g)) :
    dimPower r = g * r ∧ dimPower r ≤ 2 * g ^ 2 ∧
      Module.finrank ℚ E ≤ d * J (2 * g) := by
  have dim : ∀ n, dimPower n = g * n := by
    intro n
    induction n with
    | zero => simpa using zeroDim
    | succ n ih => rw [addDim, ih, Nat.mul_succ]
  refine ⟨dim r, ?_, ?_⟩
  · rw [dim r]
    calc
      g * r ≤ g * (2 * g) := Nat.mul_le_mul_left g hr
      _ = 2 * g ^ 2 := by ring
  · rw [← Module.finrank_mul_finrank ℚ K E]
    exact Nat.mul_le_mul hK hE

end Q473.CE74.Power1923
