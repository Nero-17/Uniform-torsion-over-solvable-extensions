import O05

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge
variable {K : Type} [Field K] {X : AbelianVariety K}

theorem p03_both_torsion_directions (u : ℕ) {H : Type} [AddCommGroup H] [Finite H]
    (α : H ≃+ ↥(division X.Points (3 ^ u)))
    (a b c d : ↥(division X.Points (3 ^ u)) →+ ↥(division X.Points (3 ^ u)))
    (ha : Function.LeftInverse b a) (hc : Function.LeftInverse d c)
    (A C : GroundMap X X) (p q : ℕ) (hp : Nat.Coprime p 3) (hq : Nat.Coprime q 3)
    (clearA : ∀ x, p • (a x).val = A.pts x.val)
    (clearC : ∀ x, q • (c x).val = C.pts x.val)
    (f : X.Points ≃+ X.Points)
    (marked : ∀ w, f (b (α w)).val = (d (α w)).val) :
    ∀ (σ : Field.absoluteGaloisGroup K) (x : ↥(division X.Points (3 ^ u))),
      f (σ • x.val) = σ • f x.val ∧
      f.symm (σ • x.val) = σ • f.symm x.val := by
  have forward := o05_forward_integral_descent u α a b c d ha hc A C p q hp hq
    clearA clearC f marked
  intro σ x
  refine ⟨forward σ x, ?_⟩
  have hx : (3 ^ u : ℕ) • x.val = 0 := x.property
  have hy : (3 ^ u : ℕ) • f.symm x.val = 0 := by
    rw [← map_nsmul, hx, map_zero]
  have he : f (σ • f.symm x.val) = σ • f (f.symm x.val) :=
    forward σ ⟨f.symm x.val, hy⟩
  apply f.injective
  rw [f.apply_symm_apply, he, f.apply_symm_apply]

end Q473Plus.Effect.RankTables
