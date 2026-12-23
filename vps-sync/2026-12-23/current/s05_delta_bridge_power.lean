import Mathlib

namespace Q473.Delta

theorem bridge_power (m : ℕ) (P : ℝ) (hm : 1 ≤ m) (hP : 1 ≤ P) :
    (max 1 (Real.sqrt (2 * (m : ℝ)) * P ^ (2 * (4 * m^2 - 1)))) ^ (8 * m^2) =
      (2 * (m : ℝ) * P ^ (4 * (4 * m^2 - 1))) ^ (4 * m^2) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : 1 ≤ Real.sqrt (2 * (m : ℝ)) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 * m by linarith)
  have lower : 1 ≤ Real.sqrt (2 * (m : ℝ)) * P ^ (2 * (4 * m^2 - 1)) :=
    hs.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_pow₀ hP))
  have sq : (Real.sqrt (2 * (m : ℝ)) * P ^ (2 * (4 * m^2 - 1))) ^ 2 =
      2 * (m : ℝ) * P ^ (4 * (4 * m^2 - 1)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul,
      show 2 * (4 * m^2 - 1) * 2 = 4 * (4 * m^2 - 1) by ring]
  rw [max_eq_right lower, show 8 * m^2 = 2 * (4 * m^2) by ring,
    pow_mul _ 2 (4 * m^2), sq]

end Q473.Delta
#print axioms Q473.Delta.bridge_power
