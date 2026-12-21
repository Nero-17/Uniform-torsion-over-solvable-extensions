import Legendre473TwoChartIff
import Legendre473ActualPairVariety

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Lie
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {L : Type} [Field L] [Algebra ℚ L] [CharZero L]

theorem finite_diagonal_decode_iff (p : FinitePoint L) :
    (pointEquiv L).symm (pointEquiv L (some p) + pointEquiv L (some p)) = none ↔
      p.val.2 = 0 ∧ (p.val.1 = 0 ∨ p.val.1 = 1 ∨ p.val.1 = 3) := by
  have hz : pointEquiv L none = 0 := rfl
  rw [← (pointEquiv L).injective.eq_iff, Equiv.apply_symm_apply, hz,
    ← two_nsmul, chart_two_iff]

theorem finite_diagonal_fieldPoint_iff (p : FinitePoint L) :
    fieldPoint ((pointEquiv L).symm
      (pointEquiv L (some p) + pointEquiv L (some p))) =
        fieldPoint (none : Option (FinitePoint L)) ↔
      p.val.2 = 0 ∧ (p.val.1 = 0 ∨ p.val.1 = 1 ∨ p.val.1 = 3) := by
  exact (fieldPointEquiv L).injective.eq_iff.trans (finite_diagonal_decode_iff p)

theorem actual_pair_diagonal_infinity_iff
    {plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget} (ha : ActualPairAddition plus)
    (p : FinitePoint L) :
    prod.lift (fieldPoint (some p)) (fieldPoint (some p)) ≫ plus =
        fieldPoint (none : Option (FinitePoint L)) ↔
      p.val.2 = 0 ∧ (p.val.1 = 0 ∨ p.val.1 = 1 ∨ p.val.1 = 3) := by
  have eq : prod.lift (fieldPoint (some p)) (fieldPoint (some p)) ≫ plus =
      fieldPoint ((pointEquiv L).symm
        (pointEquiv L (some p) + pointEquiv L (some p))) := by
    apply (fieldPointEquiv L).symm.injective
    apply (pointEquiv L).injective
    rw [ha L (some p) (some p)]
    exact ((congrArg (pointEquiv L) ((fieldPointEquiv L).symm_apply_apply _)).trans
      ((pointEquiv L).apply_symm_apply _)).symm
  rw [eq, finite_diagonal_fieldPoint_iff]

end Q473.Legendre473
