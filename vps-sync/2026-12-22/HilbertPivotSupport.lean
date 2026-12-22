import HilbertChartCones

open CategoryTheory AlgebraicGeometry

namespace HilbertPivotSupport

/-- A factorization through a chart places the image of every source point
in the chart range. Apply this to the distinguished point of the field spectrum. -/
theorem of_range {X U P : Scheme} (chart : U ⟶ P)
    (point : X ⟶ P) (s : X) {L : Type*} [Zero L] (a : L)
    (criterion : point s ∈ Set.range (fun u : U => chart u) ↔ a ≠ 0)
    (lift : X ⟶ U) (h : lift ≫ chart = point) : a ≠ 0 := by
  apply criterion.mp
  exact ⟨lift s, by rw [← h]; rfl⟩

end HilbertPivotSupport
