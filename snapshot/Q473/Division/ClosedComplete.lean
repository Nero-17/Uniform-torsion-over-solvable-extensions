import Q473.Division.ConnectedVariety
import Q473.Division.GeometricConnection

/-! Closed connected subgroups are abelian subvarieties. -/
noncomputable section
open Q473.Variety
namespace Q473.Division

theorem geometricConnectedAtPoint : GeometricConnectedAtPoint := by
  intro k _ _ Y hp hs h y
  exact connected_at_point Y hp hs h y

theorem cartierConnected : CartierConnected :=
  cartierConnected_of_connected geometricConnectedAtPoint

variable {K : Type} [Field K] [NumberField K]

/-- Construct the reduced closed subscheme, its representable group law,
smoothness, geometric connectedness and its inclusion on geometric points. -/
theorem closedSubgroupVariety (A : AbelianVariety K) : ClosedSubgroupVariety A :=
  closedSubgroupVariety_of_cartier A cartierConnected

theorem stableCMImageModel (A : AbelianVariety K)
    (comparison : ∀ (L : Type) [Field L] [NumberField L],
      (∀ X : AbelianVariety L, AnalyticUniformisation X) ∧
      ∀ X : AbelianVariety (AlgebraicClosure L), AnalyticUniformisation X)
    (split : PoincareSplitting A) : StableCMImageModel A :=
  stableCMImageModel_of_closedSubgroup A comparison split (closedSubgroupVariety A)

end Q473.Division

