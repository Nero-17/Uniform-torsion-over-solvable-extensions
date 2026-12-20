import Legendre473AddShift

namespace Q473.Variety.Legendre473

theorem shift_separate {K : Type*} [Field K] [CharZero K] (a b z : K)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    (shiftDen 0 a b ≠ 0 ∧ shiftXNum 0 1 3 a b / shiftDen 0 a b ≠ z) ∨
    (shiftDen 1 a b ≠ 0 ∧ shiftXNum 1 0 3 a b / shiftDen 1 a b ≠ z) ∨
    (shiftDen 3 a b ≠ 0 ∧ shiftXNum 3 0 1 a b / shiftDen 3 a b ≠ z) := by
  unfold shiftXNum shiftDen
  simp only [zero_mul, sub_zero, one_mul]
  by_contra! h
  obtain ⟨h0, h1, h3⟩ := h
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := hab.resolve_left (fun hn => hn rfl)
    have e1 := (div_eq_iff (show 0 - b ≠ 0 by simpa using hb)).mp
      (h1 (by simpa using hb))
    have hd : 0 - 3 * b ≠ 0 := by
      rw [zero_sub, neg_ne_zero]
      exact mul_ne_zero (by norm_num) hb
    have e3 := (div_eq_iff hd).mp (h3 hd)
    apply hb
    linear_combination (e3 - 3 * e1) / 6
  have e0 := (div_eq_iff ha).mp (h0 ha)
  by_cases he : a = b
  · subst a
    have hd : b - 3 * b ≠ 0 := by
      rw [show b - 3 * b = -2 * b by ring]
      exact mul_ne_zero (by norm_num) ha
    have e3 := (div_eq_iff hd).mp (h3 hd)
    apply ha
    linear_combination (2 * e0 + e3) / 6
  have e1 := (div_eq_iff (sub_ne_zero.mpr he)).mp (h1 (sub_ne_zero.mpr he))
  by_cases ht : a = 3 * b
  · subst a
    apply ha
    linear_combination (2 * e0 - 3 * e1) / 2
  have e3 := (div_eq_iff (sub_ne_zero.mpr ht)).mp (h3 (sub_ne_zero.mpr ht))
  have hb : b = 0 := by linear_combination (e3 - 3 * e1 + 2 * e0) / 12
  subst b
  apply ha
  linear_combination e1 - e0

end Q473.Variety.Legendre473
