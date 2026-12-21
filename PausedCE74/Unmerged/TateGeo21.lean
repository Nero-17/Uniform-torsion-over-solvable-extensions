import TateGeo12

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (h : GeometricUniformisation)

include h in
theorem geo21_normal : (metricLevelStabilizer A 3).Normal := by
  rw [← geo12_kernel A h]
  infer_instance

include h in
theorem geo21_index :
    0 < (metricLevelStabilizer A 3).index ∧
    (metricLevelStabilizer A 3).index ≤ Nat.card (Equiv.Perm (Standard A.dim)) := by
  classical
  let f := geo7Rep A (geo12Frame A h)
  have eq : (metricLevelStabilizer A 3).index = Nat.card f.range := by
    rw [← geo12_kernel A h]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
  rw [eq]
  exact ⟨Nat.card_pos, Nat.card_le_card_of_injective
    (fun x : f.range => x.val) Subtype.val_injective⟩

include h in
theorem geo21_finiteIndex : (metricLevelStabilizer A 3).FiniteIndex :=
  ⟨(geo21_index A h).1.ne'⟩

end Q473Plus.Cad.Fiber7
