import Mathlib

namespace Q473.InvariantFinite2977

variable (A F : Type*) [CommRing A] [Algebra ℚ A] [Group F]
  [MulSemiringAction F A] [SMulCommClass F ℚ A]

/-- The action preserves the rational scalars. Its fixed ring is taken
inside the coordinate ring itself. -/
theorem fixed_mem (a : A) :
    a ∈ FixedPoints.subalgebra ℚ A F ↔ ∀ g : F, g • a = a :=
  Iff.rfl

theorem fixed_finiteness [Finite F] [hA : Algebra.FiniteType ℚ A] :
    Module.Finite (FixedPoints.subalgebra ℚ A F) A ∧
    Algebra.FiniteType ℚ (FixedPoints.subalgebra ℚ A F) := by
  let B := FixedPoints.subalgebra ℚ A F
  -- The monic orbit polynomial has invariant coefficients.
  have hi : Algebra.IsIntegral B A :=
    Algebra.IsInvariant.isIntegral (FixedPoints.subalgebra ℚ A F) A F
  have ht : Algebra.FiniteType B A :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℚ B A
  have hf : Module.Finite B A := hi.finite
  have hinj : Function.Injective (algebraMap B A) := by
    intro x y h
    exact Subtype.ext h
  exact ⟨hf, ⟨fg_of_fg_of_fg ℚ B A hA.out hf.1 hinj⟩⟩

end Q473.InvariantFinite2977
