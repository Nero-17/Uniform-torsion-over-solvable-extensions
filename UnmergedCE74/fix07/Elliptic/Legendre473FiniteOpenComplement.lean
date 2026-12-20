import Legendre473AddEval

noncomputable section
namespace Q473.Legendre473

variable {L : Type} [Field L] [Algebra ℚ L] [CharZero L]

theorem finite_open_complement (x₁ x₂ y₁ y₂ : L) :
    ¬ (IsUnit (x₂ - x₁) ∨ IsUnit (y₁ + y₂)) ↔
      x₂ = x₁ ∧ y₂ = -y₁ := by
  rw [not_or, isUnit_iff_ne_zero, isUnit_iff_ne_zero, not_not, not_not,
    sub_eq_zero, add_comm y₁ y₂, add_eq_zero_iff_eq_neg]

theorem finite_chart_complement (p q : Chart false →ₐ[ℚ] L) :
    ¬ (IsUnit (q (x false) - p (x false)) ∨ IsUnit (p (y false) + q (y false))) ↔
      q (x false) = p (x false) ∧ q (y false) = -p (y false) :=
  finite_open_complement _ _ _ _

end Q473.Legendre473
