import IRigidGeometricQuot
import IImageGalois
import Q473TateTowerReduction

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Effect.RankTables

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (analytic : GeometricUniformisation)

include analytic in
theorem geoPrimaryThreeSurj :
    Function.Surjective (fun x : primary 3 A.Points => (3 : ℕ) • x) :=
  primary_surj (points_mul_surjective473 A analytic (p := 3) (by decide))

include analytic in
theorem geoTowerThreeSurj :
    Function.Surjective (reduceTowerThree ℤ_[3] (primary 3 A.Points)) :=
  reduceTowerThree_onto ℤ_[3] (primary 3 A.Points) (geoPrimaryThreeSurj A analytic)

end Q473Plus.Cad.Fiber7
