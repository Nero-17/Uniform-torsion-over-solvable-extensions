import TowerPeriod26FResidue
import Mathlib.GroupTheory.Index

namespace Q473Plus.Cad

theorem residueRestrictedImageIndex
    {k K Ω G : Type*} [Field k] [Field K] [Field Ω] [Group G]
    [Algebra ℚ k] [Algebra ℚ K] [Algebra k K] [IsScalarTower ℚ k K]
    [Algebra k Ω] [FiniteDimensional ℚ k] [FiniteDimensional ℚ K]
    [FiniteDimensional k K] [CharZero k]
    (i : K →ₐ[k] Ω) (ρ : (Ω ≃ₐ[k] Ω) →* G)
    (d : ℕ) (hd : Module.finrank ℚ K ≤ d)
    (H : Subgroup ρ.range)
    (fix : ∀ u : Ω ≃ₐ[k] Ω, (∀ x : K, u (i x) = i x) → ρ.rangeRestrict u ∈ H) :
    H.index ≠ 0 ∧ H.index ≤ d := by
  classical
  obtain ⟨_, s, hs, cover⟩ := residueRestrictedImageCover i ρ d hd
  let q : s → (ρ.range ⧸ H) := fun t => QuotientGroup.mk (ρ.rangeRestrict t.val)
  have onto : Function.Surjective q := by
    intro y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨σ, rfl⟩ := ρ.rangeRestrict_surjective a
    obtain ⟨τ, ht, u, hu, he, _⟩ := cover σ
    refine ⟨⟨τ, ht⟩, ?_⟩
    change QuotientGroup.mk (ρ.rangeRestrict τ) = _
    apply QuotientGroup.eq.mpr
    rw [he, map_mul, inv_mul_cancel_left]
    exact fix u hu
  letI := Fintype.ofSurjective q onto
  change Nat.card (ρ.range ⧸ H) ≠ 0 ∧ Nat.card (ρ.range ⧸ H) ≤ d
  rw [Nat.card_eq_fintype_card]
  refine ⟨Fintype.card_pos.ne', (Fintype.card_le_of_surjective q onto).trans ?_⟩
  simpa using hs

end Q473Plus.Cad
