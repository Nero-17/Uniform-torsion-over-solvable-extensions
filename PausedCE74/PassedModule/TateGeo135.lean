import TateGeo134

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge

theorem inverse135 {N d : ℕ} (hn : 1 < N) (hd : Nat.Coprime d N) :
    ∃ k t : ℕ, k * d = 1 + t * N := by
  letI : NeZero N := ⟨by omega⟩
  let u := ZMod.unitOfCoprime d hd
  let k : ℕ := (↑(u⁻¹) : ZMod N).val
  have hk : ((k * d : ℕ) : ZMod N) = 1 := by
    rw [Nat.cast_mul]
    change ((↑(u⁻¹) : ZMod N).val : ZMod N) * (u : ZMod N) = 1
    rw [ZMod.natCast_zmod_val]
    exact Units.inv_mul u
  have hm : (k * d) % N = 1 := by
    have h := congrArg ZMod.val hk
    rw [ZMod.val_natCast] at h
    have hv : (1 : ZMod N).val = 1 := by
      rw [← Nat.cast_one (R := ZMod N), ZMod.val_natCast, Nat.mod_eq_of_lt hn]
    exact h.trans hv
  refine ⟨k, k * d / N, ?_⟩
  have h := Nat.mod_add_div (k * d) N
  rw [hm, Nat.mul_comm N] at h
  exact h.symm

theorem cleared_three135 {K : Type} [Field K] {X : AbelianVariety K}
    {u d : ℕ} (hu : 0 < u) (hd : Nat.Coprime d 3)
    (p : ↥(division X.Points (3^u)) ≃+ ↥(division X.Points (3^u)))
    (f : GroundMap X X)
    (clear : ∀ x, d • (p x).val = f.pts x.val)
    (σ : Field.absoluteGaloisGroup K) (x y : division X.Points (3^u))
    (h : σ • x.val = y.val) : σ • (p x).val = (p y).val := by
  obtain ⟨k, t, ht⟩ := inverse135 (one_lt_pow₀ (by decide : 1 < (3 : ℕ)) hu.ne') (hd.pow_right u)
  exact cleared_action134 p f d k ⟨t, ht⟩ clear σ x y h

end Q473Plus.Effect.RankTables
