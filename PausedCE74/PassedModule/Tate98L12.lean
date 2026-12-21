import Tate94J12
import TateGeo140

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))
    {r : ℕ} (e : (Fin r → ZMod 3) ≃+ ↥(division U.variety.Points 3))
    (a : GeometricUniformisation)

theorem inverse_restrict_L12 (s : Gal L) (v : Fin r → ZMod 3) :
    letI := quotientModule_J12 U e a
    residuePointEquiv U (geometricQuot473 U.variety 3 1 a
      (geo16Rep U.variety a s ((quotientLinear_J12 U e a).symm v))).val =
      (show Gal K from residueRestriction K L s) • (residueLevel138 U 3 (e v)).val := by
  letI := quotientModule_J12 U e a
  change residuePointEquiv U (geometricQuot473 U.variety 3 1 a
    (geo16Rep U.variety a s ((quotientCoordinates_J12 U e a).symm v))).val =
    (show Gal K from residueRestriction K L s) • residuePointEquiv U (e v).val
  rw [inverse_frame_J12, residuePointEquiv_smul]

theorem inverse_layers_L12 (s : Gal L)
    (x : {z : (n : ℕ) → ↥(division A.Points (3^n)) //
      ∀ n, (z n).val = 3 • (z (n+1)).val}) (n : ℕ) :
    s • (((compatibleResidue140 U 3).symm x).val n).val =
      (residuePointEquiv U).symm ((show Gal K from residueRestriction K L s) •
        (x.val n).val) :=
  (inverse_action138 U s (x.val n).val).symm

end Q473Plus
