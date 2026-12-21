import H84Clear

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge
variable {K : Type} [Field K] {X : AbelianVariety K} {N : ℕ}

theorem inverse_clear_82
    (T : ↥(division X.Points N) ≃+ ↥(division X.Points N))
    (a : GroundMap X X) (d : ℕ)
    (comp : ∀ x, a.pts (T x).val = d • x.val) :
    ∀ x, d • (T.symm x).val = a.pts x.val := by
  intro x
  simpa only [T.apply_symm_apply] using (comp (T.symm x)).symm

theorem inverse_action_82
    (T : ↥(division X.Points N) ≃+ ↥(division X.Points N))
    (a : GroundMap X X) (d k : ℕ)
    (inv : ∃ t : ℕ, k * d = 1 + t * N)
    (comp : ∀ x, a.pts (T x).val = d • x.val)
    (σ : Field.absoluteGaloisGroup K) (x y : division X.Points N)
    (h : σ • x.val = y.val) :
    σ • (T.symm x).val = (T.symm y).val :=
  cleared_action134 T.symm a d k inv (inverse_clear_82 T a d comp) σ x y h

theorem inverse_frames_82 (u : ℕ) {H : Type} [AddCommGroup H]
    (α : H ≃+ ↥(division X.Points (3 ^ u)))
    (T U : ↥(division X.Points (3 ^ u)) ≃+ ↥(division X.Points (3 ^ u)))
    (a b : GroundMap X X) (d e k l : ℕ)
    (invT : ∃ t : ℕ, k * d = 1 + t * 3 ^ u)
    (invU : ∃ t : ℕ, l * e = 1 + t * 3 ^ u)
    (compT : ∀ x, a.pts (T x).val = d • x.val)
    (compU : ∀ x, b.pts (U x).val = e • x.val)
    (f : X.Points ≃+ X.Points)
    (marked : ∀ w, f (T.symm (α w)).val = (U.symm (α w)).val) :
    ∀ (σ : Field.absoluteGaloisGroup K) (x : ↥(division X.Points (3 ^ u))),
      f (σ • x.val) = σ • f x.val :=
  two_cleared_frames_1409 u α T.symm U.symm a b d e k l invT invU
    (inverse_clear_82 T a d compT) (inverse_clear_82 U b e compU) f marked

end Q473Plus.Effect.RankTables
