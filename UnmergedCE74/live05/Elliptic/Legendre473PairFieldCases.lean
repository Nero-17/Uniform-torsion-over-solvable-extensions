import Legendre473ActualPairVariety

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Lie
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem actualPairAddition_of_finite_and_origin
    (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)
    (left : ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (q : Option (FinitePoint L)),
      prod.lift (fieldPoint (none : Option (FinitePoint L))) (fieldPoint q) ≫ plus =
        fieldPoint q)
    (right : ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (p : FinitePoint L),
      prod.lift (fieldPoint (some p)) (fieldPoint (none : Option (FinitePoint L))) ≫ plus =
        fieldPoint (some p))
    (finite : ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (p q : FinitePoint L),
      prod.lift (fieldPoint (some p)) (fieldPoint (some q)) ≫ plus =
        fieldPoint ((pointEquiv L).symm
          (pointEquiv L (some p) + pointEquiv L (some q)))) :
    ActualPairAddition plus := by
  intro L inst alg char p q
  have decode (a : Option (FinitePoint L)) :
      (fieldPointEquiv L).symm (fieldPoint a) = a :=
    (fieldPointEquiv L).symm_apply_apply a
  have hz : pointEquiv L none = 0 := rfl
  cases p with
  | none => rw [left L q, decode, hz, zero_add]
  | some p =>
    cases q with
    | none => rw [right L p, decode, hz, add_zero]
    | some q => rw [finite L p q, decode, Equiv.apply_symm_apply]

end Q473.Legendre473
