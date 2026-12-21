import TateGeo2
import TateGeo5

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.Fiber7

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (analytic : GeometricUniformisation)

theorem geometricThreeReduction_galois
    (σ : Field.absoluteGaloisGroup K) (x : geometricTate A 3) :
    (geometricQuot473 A 3 1 analytic
      (QuotientAddGroup.mk (primaryThreeIntRep A σ x))).val =
    σ • (geometricQuot473 A 3 1 analytic (QuotientAddGroup.mk x)).val := by
  rw [geometricThreeReduction_apply A analytic, geometricThreeReduction_apply A analytic]
  exact primaryThreeIntRep_first A σ x

theorem geometricThreeReduction_galois_congr
    (σ : Field.absoluteGaloisGroup K) (x y : geometricTate A 3)
    (h : geometricQuot473 A 3 1 analytic (QuotientAddGroup.mk x) =
         geometricQuot473 A 3 1 analytic (QuotientAddGroup.mk y)) :
    geometricQuot473 A 3 1 analytic (QuotientAddGroup.mk (primaryThreeIntRep A σ x)) =
    geometricQuot473 A 3 1 analytic (QuotientAddGroup.mk (primaryThreeIntRep A σ y)) := by
  apply Subtype.ext
  rw [geometricThreeReduction_galois A analytic, geometricThreeReduction_galois A analytic, h]

end Q473Plus.Effect.RankTables
