import Mathlib

namespace Q473Plus.Lie

theorem terminal19_j_nonintegral :
    ¬ ∃ z : ℤ, (z : ℚ) = 256 * 7 ^ 3 / 36 := by
  rintro ⟨z, hz⟩
  have h : z * 36 = (256 : ℤ) * 7 ^ 3 := by
    exact_mod_cast (eq_div_iff (by norm_num : (36 : ℚ) ≠ 0)).mp hz
  norm_num at h
  omega

theorem terminal19_j_legendre_three :
    256 * (1 - (3 : ℚ) + 3 ^ 2) ^ 3 / (3 ^ 2 * (1 - 3) ^ 2) =
      256 * 7 ^ 3 / 36 := by
  norm_num

end Q473Plus.Lie
