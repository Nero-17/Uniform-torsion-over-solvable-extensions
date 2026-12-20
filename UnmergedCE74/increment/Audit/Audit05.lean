import CMark

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

theorem marked_fourth_cocycle_fixes_three
    {K : Type} [Field K] {X : AbelianVariety K} (B : BinaryProduct X X)
    (P : BinaryProduct B.variety B.variety) {u : ℕ} (hu : 0 < u)
    {H : Type} [AddCommGroup H]
    (α : H ≃+ ↥(division P.variety.Points (3^u)))
    (p q : ↥(division P.variety.Points (3^u)) ≃+ ↥(division P.variety.Points (3^u)))
    (hp : ∀ (σ : Field.absoluteGaloisGroup K) (x y : ↥(division P.variety.Points (3^u))),
      σ • x.val = y.val → σ • (p x).val = (p y).val)
    (hq : ∀ (σ : Field.absoluteGaloisGroup K) (x y : ↥(division P.variety.Points (3^u))),
      σ • x.val = y.val → σ • (q x).val = (q y).val)
    (f : P.variety.Points ≃+ P.variety.Points)
    (marked : ∀ w, f (p (α w)).val = (q (α w)).val)
    (σ : Field.absoluteGaloisGroup K) (x : ↥(division P.variety.Points 3)) :
    f.symm (σ • f (σ⁻¹ • x.val)) = x.val := by
  have hx : (3:ℕ)^u • x.val = 0 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
    rw [hn, pow_succ, mul_smul, show (3:ℕ) • x.val = 0 from x.property, smul_zero]
  have h := cMark_level_descent (X := P.variety) (3^u) α p q hp hq f marked
    σ⁻¹ ⟨x.val, hx⟩
  change f (σ⁻¹ • x.val) = σ⁻¹ • f x.val at h
  rw [h, smul_inv_smul, f.symm_apply_apply]

end Q473Plus.Effect.RankTables
