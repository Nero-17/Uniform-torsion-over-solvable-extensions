import Q473Plus.Effect.RefinedThreshold
namespace Q473Plus.Effect
open Matrix Filter Height NumberField
def absoluteCut (N : ℤ) (D : ℕ) : ℤ := min N (-(D : ℤ))

theorem normalize_cut {h : ℝ} {r D : ℕ} (hr : 0 < r) (hd : 0 < D) (N : ℤ)
    (bound : h / r ≤ (h / r) / 2 + Real.log D / r + absoluteCut N D) :
    h ≤ h / 2 + Real.log D / r + N := by
  have one : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have pos : (0 : ℝ) < r := by positivity
  have c : (absoluteCut N D : ℝ) ≤ N := by exact_mod_cast (min_le_left N (-(D : ℤ)))
  have neg : (absoluteCut N D : ℝ) ≤ -(D : ℝ) := by
    exact_mod_cast (min_le_right N (-(D : ℤ)))
  have small : Real.log D / r ≤ (D : ℝ) := by
    apply (div_le_iff₀ pos).mpr
    exact le_trans (by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < D by positivity)] :
      Real.log D ≤ (D : ℝ)) (le_mul_of_one_le_right (by positivity) one)
  have nonpos : Real.log D / r + absoluteCut N D ≤ 0 := by linarith
  have b : (h / 2) / r ≤ Real.log D / r + absoluteCut N D := by
    rw [div_right_comm]
    linarith
  have a := (div_le_iff₀ pos).mp b
  have e := mul_le_mul_of_nonpos_left one nonpos
  linarith
end Q473Plus.Effect
