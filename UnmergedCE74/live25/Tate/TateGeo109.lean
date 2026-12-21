import Mathlib

namespace Q473Plus

theorem indexTransport109 {G L : Type*} [Group G] [Group L]
    (e : G ≃* L) (H : Subgroup G) (J : Subgroup L)
    (same : ∀ x, x ∈ H ↔ e x ∈ J) : H.index = J.index := by
  let f : G ⧸ H → L ⧸ J := Quotient.map' e (by
    intro a b hab
    apply QuotientGroup.leftRel_apply.mpr
    simpa only [map_mul, map_inv] using
      (same (a⁻¹ * b)).mp (QuotientGroup.leftRel_apply.mp hab))
  let g : L ⧸ J → G ⧸ H := Quotient.map' e.symm (by
    intro a b hab
    apply QuotientGroup.leftRel_apply.mpr
    apply (same _).mpr
    simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply] using
      (QuotientGroup.leftRel_apply.mp hab))
  change Nat.card (G ⧸ H) = Nat.card (L ⧸ J)
  apply Nat.card_congr
  refine ⟨f, g, ?_, ?_⟩
  · intro x
    refine Quotient.inductionOn' x ?_
    intro a
    change (↑(e.symm (e a)) : G ⧸ H) = ↑a
    rw [e.symm_apply_apply]
  · intro x
    refine Quotient.inductionOn' x ?_
    intro a
    change (↑(e (e.symm a)) : L ⧸ J) = ↑a
    rw [e.apply_symm_apply]

theorem restrictionIndex109 {G L Γ : Type*} [Group G] [Group L] [Group Γ]
    (e : G ≃* L) (ρ : Γ →* G) (σ : Γ →* L)
    (same : ∀ t, e (ρ t) = σ t) {d : ℕ} (bound : ρ.range.index ≤ d) :
    σ.range.index ≤ d := by
  refine (indexTransport109 e ρ.range σ.range ?_).symm.le.trans bound
  intro x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, (same t).symm⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, e.injective ((same t).trans ht)⟩

end Q473Plus
