import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

namespace Q473Plus.Effect.Degree
open AlgebraicGeometry

theorem vanishing_range {X : Scheme.{0}} (Z : TopologicalSpace.Closeds X) :
    Set.range (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι = (Z : Set X) := by
  rw [Scheme.IdealSheafData.range_subschemeι] <;> rfl

end Q473Plus.Effect.Degree

