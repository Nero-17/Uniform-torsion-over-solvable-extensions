import Legendre473ConnectedCharts
import Legendre473ConnectedSection

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem legendre_geometricallyConnected : GeometricallyConnected legendreToBase :=
  legendre_connected_of_charts chart_geometricallyConnected

set_option backward.isDefEq.respectTransparency false in
theorem legendre_geometricallyReduced : GeometricallyReduced legendreToBase := by
  refine ⟨fun K _ y Y fst snd h ↦ ?_⟩
  apply +allowSynthFailures @IsReduced.of_openCover (𝒰 := legendreCover.pullback₂ fst)
  intro b
  haveI : GeometricallyIntegral (legendreIn b ≫ legendreToBase) := by
    rw [legendreIn_toBase]
    exact chart_geometricallyIntegral b
  exact GeometricallyReduced.geometrically_isReduced
    (f := legendreIn b ≫ legendreToBase) y _ _
    ((IsPullback.of_hasPullback (legendreIn b) fst).paste_vert h)

end Q473.Legendre473
