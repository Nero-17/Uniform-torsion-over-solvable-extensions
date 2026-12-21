import TateGeo103

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge
variable {K : Type} [Field K] {X : AbelianVariety K} {N : ℕ}

theorem cleared_action134
    (p : ↥(division X.Points N) ≃+ ↥(division X.Points N))
    (f : GroundMap X X) (d k : ℕ)
    (inv : ∃ t : ℕ, k * d = 1 + t * N)
    (clear : ∀ x, d • (p x).val = f.pts x.val)
    (σ : Field.absoluteGaloisGroup K) (x y : division X.Points N)
    (h : σ • x.val = y.val) : σ • (p x).val = (p y).val := by
  obtain ⟨t, ht⟩ := inv
  have recover (z : division X.Points N) : k • f.pts z.val = (p z).val := by
    rw [← clear z, ← mul_smul, ht, add_smul, one_smul, mul_smul,
      show N • (p z).val = 0 from (p z).property, smul_zero, add_zero]
  calc
    σ • (p x).val = σ • (k • f.pts x.val) := congrArg (fun z => σ • z) (recover x).symm
    _ = k • f.pts y.val := by rw [smul_comm σ, ← f.equivariant, h]
    _ = (p y).val := recover y

end Q473Plus.Effect.RankTables
