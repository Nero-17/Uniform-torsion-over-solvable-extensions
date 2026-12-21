import TateGeo3
import TateGeo7

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (h : GeometricUniformisation)

noncomputable def geo12Frame : Standard A.dim ≃+ ↥(division A.Points 3) :=
  (threeStandardEquiv A h).symm.trans (threePrimaryDivisionEquiv A.Points)

theorem geo12_kernel :
    (geo7Rep A (geo12Frame A h)).ker = metricLevelStabilizer A 3 :=
  geo7_kernel A (geo12Frame A h)

theorem geo12_fixed (s : Field.absoluteGaloisGroup K) :
    s ∈ (geo7Rep A (geo12Frame A h)).ker ↔
      ∀ w : Standard A.dim, s • ((threeStandardEquiv A h).symm w).val.val =
        ((threeStandardEquiv A h).symm w).val.val := by
  rw [geo12_kernel]
  exact metric_marking_fixed A 3 (geo12Frame A h) s

end Q473Plus.Cad.Fiber7
