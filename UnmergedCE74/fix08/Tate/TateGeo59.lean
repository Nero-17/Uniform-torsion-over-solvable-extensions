import TateGeo17
import TateGeo25

namespace Q473Plus.Cad.LevelThree
open TateFrame Q473.ITateProd Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Effect.RankTables

variable {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (analytic : GeometricUniformisation)

theorem geo59CoordinateAction (σ : Field.absoluteGaloisGroup K) (x : geometricTate A 3) :
    geo25Coordinates A analytic (primaryThreeIntRep A σ x) =
      geo7Rep A (geo12Frame A analytic) σ (geo25Coordinates A analytic x) := by
  letI := threeModule ↥(primary 3 A.Points)
  obtain ⟨a, _, _, hinv, h⟩ := geometricMarkedTowerAction A analytic
  rw [geo17_conjugate A analytic σ, ← hinv σ]
  exact h σ x

theorem geo59RecoverFrame (σ : Field.absoluteGaloisGroup K)
    (f : Standard A.dim → Standard A.dim) :
    (∀ x : geometricTate A 3, geo25Coordinates A analytic (primaryThreeIntRep A σ x) =
      f (geo25Coordinates A analytic x)) ↔
      f = ⇑(geo7Rep A (geo12Frame A analytic) σ) := by
  constructor
  · intro hf
    funext v
    obtain ⟨x, rfl⟩ := geo25Coordinates_surjective A analytic v
    exact (hf x).symm.trans (geo59CoordinateAction A analytic σ x)
  · rintro rfl
    exact geo59CoordinateAction A analytic σ

end Q473Plus.Cad.LevelThree
