import TateGeo11
import TateGeo12

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (h : GeometricUniformisation)

theorem geo15_frame_congruence (s : Field.absoluteGaloisGroup K) :
    s ∈ (geo7Rep A (geo12Frame A h)).ker ↔
      ∀ x : geometricTate A 3, ∃ y : geometricTate A 3,
        primaryGaloisRep A 3 s x - x = (3 : ℕ) • y := by
  rw [geo12_fixed]
  let r := reduceTowerThree ℤ_[3] (primary 3 A.Points)
  have test (x : geometricTate A 3) :
      (∃ y : geometricTate A 3, primaryGaloisRep A 3 s x - x = (3 : ℕ) • y) ↔
        s • (r x).val.val = (r x).val.val := by
    rw [← reduceTowerThree_kernel ℤ_[3] (primary 3 A.Points), map_sub, sub_eq_zero]
    constructor
    · intro he
      exact congrArg (fun z : ↥(threePoints (primary 3 A.Points)) => z.val.val) he
    · intro he
      exact Subtype.ext (Subtype.ext he)
  constructor
  · intro fixed x
    apply (test x).mpr
    obtain ⟨w, hw⟩ := (threeStandardEquiv A h).symm.surjective (r x)
    rw [← hw]
    exact fixed w
  · intro congr w
    obtain ⟨x, hx⟩ := geoTowerThreeSurj A h ((threeStandardEquiv A h).symm w)
    rw [← hx]
    exact (test x).mp (congr x)

include h in
theorem geo15_metric_congruence (s : Field.absoluteGaloisGroup K) :
    s ∈ metricLevelStabilizer A 3 ↔
      ∀ x : geometricTate A 3, ∃ y : geometricTate A 3,
        primaryGaloisRep A 3 s x - x = (3 : ℕ) • y := by
  rw [← geo12_kernel A h]
  exact geo15_frame_congruence A h s

end Q473Plus.Cad.Fiber7
