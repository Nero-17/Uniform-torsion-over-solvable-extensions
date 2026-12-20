import MetricFactor

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Variety Q473.DepthBridge Q473.ModelBridge Q473.PrimeBridge

theorem metric_faith {K E : Type} [Field K] [Ring E] (X : AbelianVariety K)
    (identify : E ≃+* ↥(geometricEndRing X))
    {r : ℕ} (basis : Module.Basis (Fin r) ℤ E)
    (onto : ∀ n : ℕ, ∀ t : X.Points, ∃ x : X.Points, (3:ℕ)^n • x = t)
    (descend : ∀ n : ℕ, ∀ (y : ↥(geometricEndRing X)) (f : X.Points →+ X.Points),
      (∀ x : X.Points, f ((3:ℕ)^n • x) = y.val x) → f ∈ geometricEndRing X) :
    ∀ f g : E, (∀ n : ℕ, ∀ y : ↥(division X.Points (3^n)),
      (identify f).val y.val = (identify g).val y.val) → f = g := by
  intro f g h
  have div (n : ℕ) : ∃ z : E, f - g = (3:ℕ)^n • z := by
    obtain ⟨z,hz⟩ := geometric_factor_of_descent X (3^n) (onto n) (descend n)
      (identify (f - g)) (by
        intro x hx
        rw [map_sub]
        exact sub_eq_zero.mpr (h n ⟨x,hx⟩))
    refine ⟨identify.symm z, identify.injective ?_⟩
    rw [map_nsmul, RingEquiv.apply_symm_apply]
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    change (identify (f - g)).val x = (3:ℕ)^n • z.val x
    rw [← hz x, map_nsmul]
  apply sub_eq_zero.mp
  apply basis.equivFun.injective
  rw [map_zero]
  funext i
  change basis.equivFun (f - g) i = 0
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (basis.equivFun (f - g) i).natAbs
    (show (1:ℕ) < 3 by decide)
  obtain ⟨z,hz⟩ := div n
  rw [hz, map_nsmul, Pi.smul_apply, nsmul_eq_mul] at hn ⊢
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hn
  by_cases he : basis.equivFun z i = 0
  · rw [he, mul_zero]
  · exact False.elim (Nat.not_le_of_lt hn (Nat.le_mul_of_pos_right _
      (Int.natAbs_pos.mpr he)))

#print axioms metric_faith
end Q473Plus.Effect.RankTables
