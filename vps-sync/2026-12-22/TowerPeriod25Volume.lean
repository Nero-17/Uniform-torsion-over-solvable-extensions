import Mathlib

namespace Q473Plus.Cad

open Filter

/-- Return the tower estimate to the original group. Only the fixed stage
index enters, independently of the auxiliary period cover. -/
theorem period25_original_volume
    {c : ℝ} (hc : 0 < c) {b : ℕ} (hb : 0 < b)
    (full relative : ℕ → ℕ) (volume : ℕ → ℝ)
    (index : ∀ᶠ j in atTop, full j = b * relative j)
    (estimate : ∀ᶠ j in atTop, c / 2 * (relative j : ℝ) ≤ volume j) :
    0 < c / (2 * (b : ℝ)) ∧
      ∀ᶠ j in atTop, c / (2 * (b : ℝ)) * (full j : ℝ) ≤ volume j := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine ⟨by positivity, ?_⟩
  filter_upwards [index, estimate] with j hj h
  rw [hj, Nat.cast_mul]
  refine le_trans (le_of_eq ?_) h
  field_simp

end Q473Plus.Cad
