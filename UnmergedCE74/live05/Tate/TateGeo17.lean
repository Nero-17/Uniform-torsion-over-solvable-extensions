import TateGeo11
import TateGeo12

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (h : GeometricUniformisation)

theorem geo17_intertwine (σ : Field.absoluteGaloisGroup K) (w : Standard A.dim) :
    letI := threeModule ↥(primary 3 A.Points)
    actualThreeMarking A h (geo7Rep A (geo12Frame A h) σ w) =
      geometricThreeRep A σ (actualThreeMarking A h w) := by
  letI := threeModule ↥(primary 3 A.Points)
  apply Subtype.ext
  apply Subtype.ext
  exact geo7_apply A (geo12Frame A h) σ w

theorem geo17_conjugate (σ : Field.absoluteGaloisGroup K) (w : Standard A.dim) :
    letI := threeModule ↥(primary 3 A.Points)
    geo7Rep A (geo12Frame A h) σ w =
      levelThreeMarkedRepresentation (geometricThreeRep A) (actualThreeMarking A h) σ w := by
  letI := threeModule ↥(primary 3 A.Points)
  exact ((actualThreeMarking A h).symm_apply_apply _).symm.trans
    (congrArg (actualThreeMarking A h).symm (geo17_intertwine A h σ w))

theorem geo17_coordinate (σ : Field.absoluteGaloisGroup K) (w : Standard A.dim)
    (i : Fin (2 * A.dim)) :
    letI := threeModule ↥(primary 3 A.Points)
    geo7Rep A (geo12Frame A h) σ w i =
      levelThreeMarkedRepresentation (geometricThreeRep A) (actualThreeMarking A h) σ w i := by
  exact congrFun (geo17_conjugate A h σ w) i

end Q473Plus.Cad.Fiber7
