import Mathlib

open scoped Pointwise

namespace Q473.InvariantOrbit2977

variable (F : Type*) [Group F] [finF : Finite F]
  {A : Type*} [CommRing A] [Algebra ℚ A]
  [MulSemiringAction F A] [SMulCommClass F ℚ A]

theorem contraction_iff_liesOver (P Q : Ideal A) :
    P.under ↥(FixedPoints.subalgebra ℚ A F) =
      Q.under ↥(FixedPoints.subalgebra ℚ A F) ↔
    Q.LiesOver (P.under ↥(FixedPoints.subalgebra ℚ A F)) :=
  ⟨fun h => ⟨h⟩, fun h => h.over⟩

include finF in
/-- Fibres on prime ideals of the actual invariant algebra are orbits. -/
theorem contraction_iff_orbit (P Q : Ideal A) [P.IsPrime] [Q.IsPrime] :
    P.under ↥(FixedPoints.subalgebra ℚ A F) =
      Q.under ↥(FixedPoints.subalgebra ℚ A F) ↔
    Q ∈ MulAction.orbit F P := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq
      ↥(FixedPoints.subalgebra ℚ A F) A F P Q h
    exact ⟨g, hg.symm⟩
  · rintro ⟨g, rfl⟩
    exact (P.under_smul ↥(FixedPoints.subalgebra ℚ A F) g).symm

end Q473.InvariantOrbit2977
