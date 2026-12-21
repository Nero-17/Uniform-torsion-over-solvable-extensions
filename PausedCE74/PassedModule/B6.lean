import A6

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))
    {H : Type} [AddCommGroup H] (e : H ≃+ ↥(division U.variety.Points 3))
    (f : H ≃+ ↥(division A.Points 3))

theorem crossKernel66B6 :
    (geo7Rep A f).ker.comap (residueRestriction K L) = (geo7Rep U.variety e).ker := by
  ext s
  change geo7Rep A f (residueRestriction K L s) = 1 ↔ geo7Rep U.variety e s = 1
  let u : Equiv.Perm H := ((e.trans (residueLevel138 U 3)).trans f.symm).toEquiv
  have h : geo7Rep A f (residueRestriction K L s) = u * geo7Rep U.variety e s * u⁻¹ :=
    crossFrame65A6 U e f s
  rw [h]
  constructor
  · intro he
    apply mul_left_cancel (a := u)
    calc
      u * geo7Rep U.variety e s = (u * geo7Rep U.variety e s * u⁻¹) * u := by
        rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = u * 1 := by rw [he, one_mul, mul_one]
  · intro he
    rw [he, mul_one, mul_inv_cancel]

theorem levelThree66B6 :
    (metricLevelStabilizer A 3).comap (residueRestriction K L) =
      metricLevelStabilizer U.variety 3 := by
  have h := crossKernel66B6 U (AddEquiv.refl ↥(division U.variety.Points 3))
    (residueLevel138 U 3)
  rw [geo7_kernel, geo7_kernel] at h
  exact h

theorem levelField66B6 :
    IntermediateField.fixedField ((metricLevelStabilizer A 3).comap (residueRestriction K L)) =
      IntermediateField.fixedField (metricLevelStabilizer U.variety 3) := by
  rw [levelThree66B6 U]

end Q473Plus.Effect.RankTables
