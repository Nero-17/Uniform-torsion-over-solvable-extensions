import R07

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge

theorem u07_character_marking {K : Type} [Field K] {X : AbelianVariety K}
    (u : ℕ) {H G : Type} [AddCommGroup H] [Finite H] [CommGroup G]
    (α : H ≃+ ↥(division X.Points (3 ^ u)))
    (a : ↥(division X.Points (3 ^ u)) ≃+ ↥(division X.Points (3 ^ u)))
    (A : GroundMap X X) (p : ℕ) (hp : p.Prime) (hne : p ≠ 3)
    (clearA : ∀ z, p • (a z).val = A.pts z.val)
    (μ ν : ↥(division X.Points (3 ^ u)) →+
      ↥(division X.Points (3 ^ u)) →+ Additive G)
    (integral : (q07_dual (p • a.toAddMonoidHom)).comp
      (μ.comp (p • a.toAddMonoidHom)) = (p ^ 2 : ℕ) • ν)
    (standard : H → H → Additive G)
    (marked : ∀ x y, μ (α x) (α y) = standard x y) :
    ∀ x y, ν ((α.trans a.symm) x) ((α.trans a.symm) y) = standard x y := by
  have hc : Nat.Coprime p 3 := (Nat.coprime_primes hp (by decide : Nat.Prime 3)).2 hne
  obtain ⟨β, hb, hs⟩ := r07_symplectic_marking (3 ^ u) α
    a.toAddMonoidHom a.symm.toAddMonoidHom a.symm_apply_apply A p
    (hc.pow_right u) clearA (q07_dual (p • a.toAddMonoidHom)) μ ν
    (AddMonoidHom.id _) integral (fun _ _ => rfl) standard marked
  intro x y
  have h := hs x y
  rw [hb x, hb y] at h
  exact h

end Q473Plus.Effect.RankTables
