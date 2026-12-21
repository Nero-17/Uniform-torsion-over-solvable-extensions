import IRigidGeometricQuot
import Q473TateTowerReduction

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.Fiber7

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (analytic : GeometricUniformisation)

theorem geometricThreeReduction_apply
    (x : tower ℤ_[3] 3 ↥(primary 3 A.Points)) :
    (geometricQuot473 A 3 1 analytic (QuotientAddGroup.mk x)).val =
      (reduceTowerThree ℤ_[3] ↥(primary 3 A.Points) x).val.val :=
  geometricQuot473_apply A analytic 3 1 x

theorem geometricThreeReduction_kernel
    (x : tower ℤ_[3] 3 ↥(primary 3 A.Points)) :
    geometricQuot473 A 3 1 analytic (QuotientAddGroup.mk x) = 0 ↔
      ∃ y : tower ℤ_[3] 3 ↥(primary 3 A.Points), x = (3 : ℕ) • y := by
  rw [← reduceTowerThree_kernel ℤ_[3] ↥(primary 3 A.Points) x]
  have h := geometricThreeReduction_apply A analytic x
  constructor
  · intro hx
    apply Subtype.ext
    apply Subtype.ext
    rw [hx] at h
    exact h.symm
  · intro hx
    apply Subtype.ext
    rw [hx] at h
    exact h

end Q473Plus.Effect.RankTables
