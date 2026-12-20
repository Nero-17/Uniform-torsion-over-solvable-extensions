import Mathlib

namespace Q473.Legendre473

variable {K : Type*} [Field K] [CharZero K]

theorem finite_add_cover (x a : K) :
    x ≠ a ∨
    (x ≠ 0 ∧ 0 + (0 - 1) * (0 - 3) / (x - 0) ≠ a) ∨
    (x ≠ 1 ∧ 1 + (1 - 0) * (1 - 3) / (x - 1) ≠ a) ∨
    (x ≠ 3 ∧ 3 + (3 - 0) * (3 - 1) / (x - 3) ≠ a) := by
  by_cases h : x = a
  · subst a
    right
    by_cases hz : x = 0
    · subst x
      right
      left
      norm_num
    by_cases ho : x = 1
    · subst x
      left
      norm_num
    by_cases hfix : 0 + (0 - 1) * (0 - 3) / (x - 0) = x
    · right
      left
      refine ⟨ho, ?_⟩
      intro he
      rw [zero_add, sub_zero, div_eq_iff hz] at hfix
      have he' := (div_eq_iff (sub_ne_zero.mpr ho)).mp
        (show (1 - 0) * (1 - 3) / (x - 1) = x - 1 by
          exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans he))
      have hx : x = 3 := by linear_combination (he' - hfix) / 2
      rw [hx] at hfix
      norm_num at hfix
    · exact Or.inl ⟨hz, hfix⟩
  · exact Or.inl h

theorem infinity_add_cover (a : K) : (0 : K) ≠ a ∨ (1 : K) ≠ a ∨ (3 : K) ≠ a := by
  by_cases h : (0 : K) = a
  · subst a
    exact Or.inr (Or.inl one_ne_zero)
  · exact Or.inl h

end Q473.Legendre473
