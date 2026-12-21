import Legendre473ActualPairVariety

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Lie
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {L : Type} [Field L] [Algebra ℚ L] [CharZero L]

theorem finite_pair_infinity_iff (p q : FinitePoint L) :
    (pointEquiv L).symm (pointEquiv L (some p) + pointEquiv L (some q)) = none ↔
      q = FinitePoint.flip p := by
  constructor
  · intro h
    have hz := congrArg (pointEquiv L) h
    rw [Equiv.apply_symm_apply] at hz
    change pointEquiv L (some p) + pointEquiv L (some q) = 0 at hz
    apply Option.some.inj
    apply (pointEquiv L).injective
    rw [actual_point_flip]
    exact eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans hz)
  · rintro rfl
    apply (pointEquiv L).injective
    rw [Equiv.apply_symm_apply, actual_point_flip, add_neg_cancel]
    rfl

theorem finite_pair_flip_of_vertical (p q : FinitePoint L)
    (hx : q.val.1 = p.val.1) (hne : q ≠ p) : q = FinitePoint.flip p := by
  have he : q.val.2 ^ 2 = p.val.2 ^ 2 := by rw [q.property, p.property, hx]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hy | hy
  · exact (hne (Subtype.ext (Prod.ext hx hy))).elim
  · exact Subtype.ext (Prod.ext hx hy)

theorem finite_inverse_pair_target (p : FinitePoint L) :
    fieldPoint ((pointEquiv L).symm
      (pointEquiv L (some p) + pointEquiv L (some (FinitePoint.flip p)))) =
      fieldPoint (none : Option (FinitePoint L)) := by
  rw [(finite_pair_infinity_iff p (FinitePoint.flip p)).mpr rfl]

theorem finite_pair_split_inverse (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)
    (inverse : ∀ p : FinitePoint L, prod.lift (fieldPoint (some p))
      (fieldPoint (some (FinitePoint.flip p))) ≫ plus =
        fieldPoint (none : Option (FinitePoint L)))
    (other : ∀ p q : FinitePoint L, q ≠ FinitePoint.flip p →
      prod.lift (fieldPoint (some p)) (fieldPoint (some q)) ≫ plus =
        fieldPoint ((pointEquiv L).symm
          (pointEquiv L (some p) + pointEquiv L (some q))))
    (p q : FinitePoint L) :
    prod.lift (fieldPoint (some p)) (fieldPoint (some q)) ≫ plus =
      fieldPoint ((pointEquiv L).symm
        (pointEquiv L (some p) + pointEquiv L (some q))) := by
  by_cases h : q = FinitePoint.flip p
  · subst q
    exact (inverse p).trans (finite_inverse_pair_target p).symm
  · exact other p q h

end Q473.Legendre473
