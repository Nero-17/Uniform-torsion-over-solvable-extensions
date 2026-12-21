import Legendre473ActualPairVariety

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Lie

variable (plus : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)

theorem actualPair_connected (ha : ActualPairAddition plus) :
    GeometricallyConnected (actualPairVariety plus ha).obj.hom :=
  (actualPairVariety plus ha).connected

theorem actualPairAddition_unique_on_fields
    (other : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)
    (ha : ActualPairAddition plus) (hb : ActualPairAddition other)
    (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
    (p q : Option (FinitePoint L)) :
    prod.lift (fieldPoint p) (fieldPoint q) ≫ plus =
      prod.lift (fieldPoint p) (fieldPoint q) ≫ other := by
  apply (fieldPointEquiv L).symm.injective
  apply (pointEquiv L).injective
  exact (ha L p q).trans (hb L p q).symm

end Q473.Legendre473
