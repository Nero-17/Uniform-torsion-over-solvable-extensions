import Audit05Join
import MetricFactor

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

theorem marked_fourth_full_level_difference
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
    (surj : ∀ t : P.variety.Points, ∃ x : P.variety.Points, (3:ℕ)^u • x = t)
    (descent : ∀ (y : ↥(geometricEndRing P.variety)) (g : P.variety.Points →+ P.variety.Points),
      (∀ x : P.variety.Points, g ((3:ℕ)^u • x) = y.val x) → g ∈ geometricEndRing P.variety) :
    (∃ z : ↥(geometricEndRing P.variety), c = 1 + (3:ℕ)^u • z) ∧
    (∃ z : ↥(geometricEndRing P.variety), c = 1 + (3:ℕ) • z) := by
  have vanish : ∀ x : P.variety.Points, (3:ℕ)^u • x = 0 →
      (c - 1 : ↥(geometricEndRing P.variety)).val x = 0 := by
    intro x hx
    have h := cMark_level_descent (X := P.variety) (3^u) α p q hp hq f marked
      σ⁻¹ ⟨x,hx⟩
    change f (σ⁻¹ • x) = σ⁻¹ • f x at h
    change c.val x - x = 0
    rw [hc, h, smul_inv_smul, f.symm_apply_apply, sub_self]
  obtain ⟨z,hz⟩ := geometric_factor_of_descent P.variety (3^u) surj descent (c - 1) vanish
  have eq : c = 1 + (3:ℕ)^u • z := by
    rw [add_comm, ← sub_eq_iff_eq_add]
    refine Subtype.ext (AddMonoidHom.ext fun x => ?_)
    exact (hz x).symm.trans (map_nsmul z.val (3^u) x)
  refine ⟨⟨z,eq⟩, ?_⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  refine ⟨(3:ℕ)^n • z, ?_⟩
  rw [eq, hn, pow_succ', mul_smul]

end Q473Plus.Effect.RankTables
