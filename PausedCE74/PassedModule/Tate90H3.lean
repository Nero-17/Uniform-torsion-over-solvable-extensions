import TateGeo12
import Tate80F3

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (h : GeometricUniformisation)

theorem frame90H3 (x : Standard A.dim) :
    threePrimaryDivisionEquiv A.Points ((threeStandardEquiv A h).symm x) =
      geo12Frame A h x := rfl

theorem change90H3 (f : ↥(threePoints ↥(primary 3 A.Points)) ≃+ Standard A.dim)
    (x : Standard A.dim) :
    geo12Frame A h (change80F3 (threeStandardEquiv A h) f x) =
      threePrimaryDivisionEquiv A.Points (f.symm x) := by
  rw [← frame90H3, change80F3_apply, AddEquiv.symm_apply_apply]

theorem galois90H3 (f : ↥(threePoints ↥(primary 3 A.Points)) ≃+ Standard A.dim)
    (σ : Field.absoluteGaloisGroup K) (x y : Standard A.dim) :
    σ • (geo12Frame A h (change80F3 (threeStandardEquiv A h) f x)).val =
      (geo12Frame A h (change80F3 (threeStandardEquiv A h) f y)).val ↔
    σ • (f.symm x).val.val = (f.symm y).val.val := by
  rw [change90H3, change90H3, threePrimaryDivisionEquiv_apply,
    threePrimaryDivisionEquiv_apply]

theorem kernel90H3 (f : ↥(threePoints ↥(primary 3 A.Points)) ≃+ Standard A.dim)
    (σ : Field.absoluteGaloisGroup K) :
    σ ∈ (geo7Rep A (geo12Frame A h)).ker ↔
      ∀ x : Standard A.dim, σ • (f.symm x).val.val = (f.symm x).val.val := by
  rw [geo12_kernel]
  exact metric_marking_fixed A 3 (f.symm.trans (threePrimaryDivisionEquiv A.Points)) σ

end Q473Plus.Cad.Fiber7
