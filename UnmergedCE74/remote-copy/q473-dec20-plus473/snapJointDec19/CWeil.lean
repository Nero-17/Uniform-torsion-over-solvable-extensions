import Mathlib

namespace Q473Plus.Effect.RankTables

open Module

theorem weil_fixed_and_degree
    {K L k : Type} [Field K] [Field L] [Field k]
    [Algebra ℚ K] [Algebra ℚ k] [Algebra ℚ L]
    [Algebra K L] [Algebra k L]
    [IsScalarTower ℚ K L] [IsScalarTower ℚ k L]
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ k]
    [FiniteDimensional K L] [FiniteDimensional k L] [IsGalois K L]
    {G T Ω : Type} [Finite G] [Group G]
    (rep : (L ≃ₐ[K] L) →* G) (faithful : Function.Injective rep)
    {Γ : Type} (act : Γ → T → T) (roots : Γ → Ω → Ω)
    (pair : T → T → Ω)
    (equivariant : ∀ σ x y, pair (act σ x) (act σ y) = roots σ (pair x y))
    (ζ : Ω) (primitiveValue : ∃ x y, pair x y = ζ)
    {N d : ℕ} (cyclotomic : finrank ℚ k = Nat.totient N)
    (bound : finrank ℚ K ≤ d) :
    (∀ σ, (∀ x, act σ x = x) → roots σ ζ = ζ) ∧
    finrank ℚ L ≤ d * Nat.card G ∧
    finrank k L ≤ d * Nat.card G / Nat.totient N := by
  have relative : finrank K L ≤ Nat.card G := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact Nat.card_le_card_of_injective rep faithful
  have absolute : finrank ℚ L ≤ d * Nat.card G := by
    rw [← Module.finrank_mul_finrank ℚ K L]
    exact Nat.mul_le_mul bound relative
  refine ⟨?_, absolute, ?_⟩
  · intro σ fixed
    obtain ⟨x, y, h⟩ := primitiveValue
    rw [← h, ← equivariant, fixed x, fixed y]
  · rw [← cyclotomic]
    apply (Nat.le_div_iff_mul_le (Module.finrank_pos : 0 < finrank ℚ k)).2
    rw [Nat.mul_comm, Module.finrank_mul_finrank]
    exact absolute

end Q473Plus.Effect.RankTables
