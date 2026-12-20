import MetricFixedClassCount
import Q473.DepthBridge.FinitePowers

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
variable {K : Type} [Field K] {X : AbelianVariety K}

theorem tower24_square_stabilizer (B : BinaryProduct X X) (N : ℕ) :
    metricLevelStabilizer B.variety N = metricLevelStabilizer X N := by
  ext σ
  constructor
  · intro h x
    have fixed := h (⟨B.inl.pts x.val, by
      change N • B.inl.pts x.val = 0
      rw [← map_nsmul, show N • x.val = 0 from x.property, map_zero]⟩ :
      ↥(division B.variety.Points N))
    change σ • B.inl.pts x.val = B.inl.pts x.val at fixed
    rw [← B.inl.equivariant] at fixed
    have eq := congrArg B.points fixed
    rw [B.inl_apply, B.inl_apply] at eq
    exact congrArg Prod.fst eq
  · intro h x
    apply B.points.injective
    apply Prod.ext
    · rw [← B.fst_apply, ← B.fst_apply, B.fst.equivariant]
      exact h ⟨B.fst.pts x.val, by
        change N • B.fst.pts x.val = 0
        rw [← map_nsmul, show N • x.val = 0 from x.property, map_zero]⟩
    · rw [← B.snd_apply, ← B.snd_apply, B.snd.equivariant]
      exact h ⟨B.snd.pts x.val, by
        change N • B.snd.pts x.val = 0
        rw [← map_nsmul, show N • x.val = 0 from x.property, map_zero]⟩

theorem tower24_fourth_stabilizer (B : BinaryProduct X X)
    (P : BinaryProduct B.variety B.variety) (N : ℕ) :
    metricLevelStabilizer P.variety N = metricLevelStabilizer X N :=
  (tower24_square_stabilizer P N).trans (tower24_square_stabilizer B N)

#print axioms tower24_fourth_stabilizer
end Q473Plus.Effect.RankTables
