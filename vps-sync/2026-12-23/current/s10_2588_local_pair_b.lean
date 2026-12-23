import Mathlib

namespace Q473.CE74

theorem ray_zero_order_2588 (m ε e v s z : ℝ) (finiteRay : Prop)
    (hm : 0 ≤ m) (he : 1 ≤ e) (hs : 0 < s)
    (boundary : m * ε * e * v ≤ z)
    (deduction : ε * v < 1 → finiteRay → m * e / s ≤ z)
    (marked : ε * v < 1 →
      ((finiteRay ∧ e < s) ∨ (¬ finiteRay ∧ ε * e * v < 1)) → m * e ≤ z) :
    m ≤ z := by
  have viaBoundary (h : 1 ≤ ε * e * v) : m ≤ z := by
    calc
      m = m * 1 := (mul_one m).symm
      _ ≤ m * (ε * e * v) := mul_le_mul_of_nonneg_left h hm
      _ = m * ε * e * v := by ring
      _ ≤ z := boundary
  have viaMark : m ≤ m * e := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he hm
  by_cases short : ε * v < 1
  · by_cases hf : finiteRay
    · by_cases small : e < s
      · exact viaMark.trans (marked short (Or.inl ⟨hf, small⟩))
      · exact le_trans ((le_div_iff₀ hs).2
          (mul_le_mul_of_nonneg_left (le_of_not_gt small) hm)) (deduction short hf)
    · by_cases small : ε * e * v < 1
      · exact viaMark.trans (marked short (Or.inr ⟨hf, small⟩))
      · exact viaBoundary (le_of_not_gt small)
  · apply viaBoundary
    calc
      (1 : ℝ) = 1 * 1 := by simp
      _ ≤ (ε * v) * e := mul_le_mul (le_of_not_gt short) he zero_le_one
        (zero_le_one.trans (le_of_not_gt short))
      _ = ε * e * v := by ring

end Q473.CE74
