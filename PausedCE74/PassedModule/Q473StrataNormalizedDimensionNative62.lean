import Q473StrataNormalizedGrowthNative58
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open scoped ENat

theorem normalizedInitialDimNative62 {σ ι : Type*} [Fintype σ] [Fintype ι]
    (K : Type*) [Field K] (m : ι → σ →₀ ℕ) (hm : ∀ i, m i ≠ 0)
    (rank : ℕ → ℕ) (d a b t c : ℕ)
    (lo : ∀ n, (n+1)^d ≤ rank (a*n))
    (hi : ∀ n, rank n ≤ t*(b*n+1)^d)
    (upper : ∀ n, rank n ≤ Nat.card {e : σ →₀ ℕ //
        (∀ x, e x ≤ n) ∧ ∀ i, ¬ m i ≤ e})
    (lower : ∀ n, Nat.card {e : σ →₀ ℕ //
        (∀ x, e x ≤ n) ∧ ∀ i, ¬ m i ≤ e} ≤ rank (c*n)) :
    ringKrullDim (MvPolynomial σ K ⧸ initialSpanNative38 K m) = (d : WithBot ℕ∞) := by
  classical
  have bound := fun r => normalizedInitialBoundNative58 K m rank d a b t c r lo hi upper lower
  refine le_antisymm ((bound d).mpr le_rfl) ?_
  have witness : ∃ S : Finset σ, (∀ i, ¬ (m i).support ⊆ S) ∧ d ≤ S.card := by
    cases d with
    | zero =>
      refine ⟨∅,?_,Nat.zero_le _⟩
      intro i h
      exact hm i (Finsupp.support_eq_empty.mp (Finset.Subset.antisymm h (Finset.empty_subset _)))
    | succ n =>
      by_contra! h
      apply Nat.not_succ_le_self n
      apply (bound n).mp
      rw [initialDimensionNative46 K m,iSup_le_iff]
      intro S
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDim_eq_zero_of_field,zero_add,Nat.cast_le]
      simpa [Nat.card_eq_fintype_card] using Nat.le_of_lt_succ (h S.val S.property)
  obtain ⟨S,hs,hd⟩ := witness
  refine le_trans ?_ (coordinateLowerNative40 K m S hs)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field,zero_add,Nat.cast_le]
  simpa [Nat.card_eq_fintype_card] using hd

#print axioms normalizedInitialDimNative62
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

