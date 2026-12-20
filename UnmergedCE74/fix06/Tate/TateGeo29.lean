import TateGeo15
import TateGeo21

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (h : GeometricUniformisation)

/-- The inverse image of the level-three principal congruence subgroup. -/
def geo29Congruence (analytic : GeometricUniformisation) :
    Subgroup (Field.absoluteGaloisGroup K) where
  carrier := {s | ∀ x : geometricTate A 3, ∃ y : geometricTate A 3,
    primaryGaloisRep A 3 s x - x = (3 : ℕ) • y}
  one_mem' := (geo15_metric_congruence A analytic 1).mp
    (metricLevelStabilizer A 3).one_mem
  mul_mem' := by
    intro s t hs ht
    exact (geo15_metric_congruence A analytic (s * t)).mp
      ((metricLevelStabilizer A 3).mul_mem
        ((geo15_metric_congruence A analytic s).mpr hs)
        ((geo15_metric_congruence A analytic t).mpr ht))
  inv_mem' := by
    intro s hs
    exact (geo15_metric_congruence A analytic s⁻¹).mp
      ((metricLevelStabilizer A 3).inv_mem
        ((geo15_metric_congruence A analytic s).mpr hs))

theorem geo29_eq : geo29Congruence A h = metricLevelStabilizer A 3 := by
  apply Subgroup.ext
  intro s
  exact (geo15_metric_congruence A h s).symm

theorem geo29_frame_kernel :
    geo29Congruence A h = (geo7Rep A (geo12Frame A h)).ker := by
  apply Subgroup.ext
  intro s
  exact (geo15_frame_congruence A h s).symm

theorem geo29_normal_index :
    (geo29Congruence A h).Normal ∧ (geo29Congruence A h).FiniteIndex ∧
    0 < (geo29Congruence A h).index ∧
    (geo29Congruence A h).index ≤ Nat.card (Equiv.Perm (Standard A.dim)) := by
  rw [geo29_eq A h]
  exact ⟨geo21_normal A h, geo21_finiteIndex A h, geo21_index A h⟩

end Q473Plus.Cad.Fiber7
