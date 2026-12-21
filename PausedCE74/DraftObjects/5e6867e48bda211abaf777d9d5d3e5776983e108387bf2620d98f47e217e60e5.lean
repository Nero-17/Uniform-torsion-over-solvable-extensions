import TateGeo1
import TateGeo12
import TateGeo14

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables

theorem b08_frame_kernel_iff_tower {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (h : GeometricUniformisation)
    (σ : Field.absoluteGaloisGroup K) :
    σ ∈ (geo7Rep A (geo12Frame A h)).ker ↔
      ∀ x : geometricTate A 3,
        geometricQuot473 A 3 1 h (QuotientAddGroup.mk (primaryThreeIntRep A σ x)) =
        geometricQuot473 A 3 1 h (QuotientAddGroup.mk x) := by
  rw [geo12_fixed]
  constructor
  · intro fixed x
    apply Subtype.ext
    rw [geometricThreeReduction_galois, geometricThreeReduction_apply]
    have hw := fixed (threeStandardEquiv A h (reduceTowerThree ℤ_[3] (primary 3 A.Points) x))
    rw [AddEquiv.symm_apply_apply] at hw
    exact hw
  · intro fixed w
    obtain ⟨x,hx⟩ := geoTowerThreeSurj A h ((threeStandardEquiv A h).symm w)
    have hw := congrArg Subtype.val (fixed x)
    rw [geometricThreeReduction_galois, geometricThreeReduction_apply, hx] at hw
    exact hw

end Q473Plus.Cad.Fiber7
