import Mathlib

namespace Q473.CE74.L907

def threshold (a D n : ℕ) (C : ℚ) : ℤ :=
  ⌊-C / (2 * (a : ℚ)) - (D : ℚ) / n⌋ - 1

theorem threshold_lt {a D n d : ℕ} (C : ℚ) (ha : 0 < a)
    (hn : 0 < n) (hd : 0 < d) (hD : d ≤ D) :
    (threshold a D n C : ℝ) <
      -(C : ℝ) / (2 * (a : ℝ)) - Real.log (d : ℝ) / n := by
  have hlog : Real.log (d : ℝ) ≤ (D : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (d : ℝ) by positivity)
    have h' : (d : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hdiv := div_le_div_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) n)
  have hf : (threshold a D n C : ℚ) < -C / (2 * (a : ℚ)) - (D : ℚ) / n := by
    unfold threshold
    rw [Int.cast_sub, Int.cast_one]
    exact lt_of_lt_of_le (sub_lt_self _ zero_lt_one) (Int.floor_le _)
  have hr := (Rat.cast_lt (K := ℝ)).mpr hf
  push_cast at hr
  exact hr.trans_le (sub_le_sub_left hdiv _)

theorem empty_boundary {K ι : Type*} [Group K]
    (ord : ι → K →* Multiplicative ℤ) (s : Finset ι) (w : ι → ℝ) :
    (∀ v, (ord v 1).toAdd = 0) ∧
      (∑ v ∈ s, w v * ((ord v 1).toAdd : ℝ)) = 0 := by
  have h : ∀ v, (ord v 1).toAdd = 0 := fun v => by rw [map_one]; rfl
  exact ⟨h, by simp [h]⟩

end Q473.CE74.L907