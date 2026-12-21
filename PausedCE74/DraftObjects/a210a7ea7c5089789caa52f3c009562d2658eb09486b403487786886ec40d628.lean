import Audit05

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

theorem marked_fourth_cocycle_integral_difference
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
    (σ : Field.absoluteGaloisGroup K)
    (c : ↥(geometricEndRing P.variety))
    (hc : ∀ x, c.val x = f.symm (σ • f (σ⁻¹ • x)))
    (factor : ∀ y : ↥(geometricEndRing P.variety),
      (∀ x : P.variety.Points, (3:ℕ) • x = 0 → y.val x = 0) →
      ∃ z : ↥(geometricEndRing P.variety), ∀ x : P.variety.Points,
        z.val ((3:ℕ) • x) = y.val x) :
    ∃ z : ↥(geometricEndRing P.variety), c = 1 + (3:ℕ) • z := by
  have vanish : ∀ x : P.variety.Points, (3:ℕ) • x = 0 →
      (c - 1 : ↥(geometricEndRing P.variety)).val x = 0 := by
    intro x hx
    change c.val x - x = 0
    rw [hc]
    exact sub_eq_zero.mpr (marked_fourth_cocycle_fixes_three B P hu α p q hp hq
      f marked σ ⟨x,hx⟩)
  obtain ⟨z,hz⟩ := factor (c - 1) vanish
  refine ⟨z, ?_⟩
  rw [add_comm, ← sub_eq_iff_eq_add]
  refine Subtype.ext (AddMonoidHom.ext fun x => ?_)
  exact (hz x).symm.trans (map_nsmul z.val 3 x)

end Q473Plus.Effect.RankTables
