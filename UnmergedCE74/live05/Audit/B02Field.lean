import Legendre473ActualPairUnique

namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Lie

theorem b02_addition_unique_all_field_points
    (plus other : fieldTarget ⨯ fieldTarget ⟶ fieldTarget)
    (ha : ActualPairAddition plus) (hb : ActualPairAddition other)
    (L : Type) [Field L] [Algebra ℚ L]
    (p q : Option (FinitePoint L)) :
    prod.lift (fieldPoint p) (fieldPoint q) ≫ plus =
      prod.lift (fieldPoint p) (fieldPoint q) ≫ other := by
  letI : CharZero L := ⟨by
    intro m n h
    apply Nat.cast_injective (R := ℚ)
    apply (algebraMap ℚ L).injective
    simpa only [map_natCast] using h⟩
  exact actualPairAddition_unique_on_fields plus other ha hb L p q

end Q473.Legendre473
