import H84Clear
namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge
variable {K : Type} [Field K] {X : AbelianVariety K}

theorem inverse_frames_of_cleared_composites_1409 (u : ℕ)
    {H : Type} [AddCommGroup H]
    (α : H ≃+ ↥(division X.Points (3 ^ u)))
    (p q : ↥(division X.Points (3 ^ u)) ≃+ ↥(division X.Points (3 ^ u)))
    (a b : GroundMap X X) (d e k l : ℕ)
    (invp : ∃ t : ℕ, k * d = 1 + t * 3 ^ u)
    (invq : ∃ t : ℕ, l * e = 1 + t * 3 ^ u)
    (leftp : ∀ x, a.pts (p x).val = d • x.val)
    (leftq : ∀ x, b.pts (q x).val = e • x.val)
    (f : X.Points ≃+ X.Points)
    (marked : ∀ w, f (p.symm (α w)).val = (q.symm (α w)).val) :
    ∀ (σ : Field.absoluteGaloisGroup K) (x : ↥(division X.Points (3 ^ u))),
      f (σ • x.val) = σ • f x.val := by
  refine two_cleared_frames_1409 u α p.symm q.symm a b d e k l invp invq ?_ ?_ f marked
  · intro x
    simpa only [AddEquiv.apply_symm_apply] using (leftp (p.symm x)).symm
  · intro x
    simpa only [AddEquiv.apply_symm_apply] using (leftq (q.symm x)).symm

end Q473Plus.Effect.RankTables
