import P03

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge
variable {K : Type} [Field K] {X : AbelianVariety K}

theorem q03_conjugate_difference_level_identity (u : ℕ) {H : Type} [AddCommGroup H] [Finite H]
    (α : H ≃+ ↥(division X.Points (3 ^ u)))
    (a b c d : ↥(division X.Points (3 ^ u)) →+ ↥(division X.Points (3 ^ u)))
    (ha : Function.LeftInverse b a) (hc : Function.LeftInverse d c)
    (A C : GroundMap X X) (p q : ℕ) (hp : Nat.Coprime p 3) (hq : Nat.Coprime q 3)
    (clearA : ∀ x, p • (a x).val = A.pts x.val)
    (clearC : ∀ x, q • (c x).val = C.pts x.val)
    (f : X.Points ≃+ X.Points)
    (marked : ∀ w, f (b (α w)).val = (d (α w)).val) :
    ∀ (σ : Field.absoluteGaloisGroup K) (x : ↥(division X.Points (3 ^ u))),
      f.symm (σ • f (σ⁻¹ • x.val)) = x.val := by
  have equiv := p03_both_torsion_directions u α a b c d ha hc A C p q hp hq
    clearA clearC f marked
  intro σ x
  rw [(equiv σ⁻¹ x).1, smul_inv_smul, f.symm_apply_apply]

end Q473Plus.Effect.RankTables
