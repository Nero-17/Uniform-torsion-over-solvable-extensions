import Q473StrataInitialDimensionNative46
import Q473StrataStandardLowerNative50
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open scoped ENat

theorem initialGrowthNative54 {σ ι : Type*} [Fintype σ] [Fintype ι]
    (K : Type*) [Field K] (m : ι → σ →₀ ℕ) (r : ℕ) :
    ringKrullDim (MvPolynomial σ K ⧸ initialSpanNative38 K m) ≤ (r : WithBot ℕ∞) ↔
    ∃ C : ℕ, ∀ d : ℕ, Nat.card {e : σ →₀ ℕ //
        (∀ x, e x ≤ d) ∧ ∀ i, ¬ m i ≤ e} ≤ C * (d + 1)^r := by
  classical
  rw [← growthIffNative50 m r,initialDimensionNative46 K m,iSup_le_iff]
  constructor
  · intro h S hS
    have hs := h ⟨S,hS⟩
    change ringKrullDim (MvPolynomial ↥S K) ≤ (r : WithBot ℕ∞) at hs
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field,zero_add,Nat.cast_le] at hs
    simpa [Nat.card_eq_fintype_card] using hs
  · intro h S
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field,zero_add,Nat.cast_le]
    simpa [Nat.card_eq_fintype_card] using h S.val S.property

#print axioms initialGrowthNative54
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
