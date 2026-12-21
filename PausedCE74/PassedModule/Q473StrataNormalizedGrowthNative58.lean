import Q473StrataQuotientGrowthNative54
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open scoped ENat

theorem normalizedGrowthNative58 (rank : ℕ → ℕ) (d a b t r : ℕ)
    (lo : ∀ n, (n+1)^d ≤ rank (a*n))
    (hi : ∀ n, rank n ≤ t*(b*n+1)^d) :
    d ≤ r ↔ ∃ C : ℕ, ∀ n : ℕ, rank n ≤ C*(n+1)^r := by
  constructor
  · intro le
    refine ⟨t*(b+1)^d,?_⟩
    intro n
    have h : b*n+1 ≤ (b+1)*(n+1) := by
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
      omega
    refine (hi n).trans ((Nat.mul_le_mul_left t (Nat.pow_le_pow_left h d)).trans ?_)
    rw [mul_pow,← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) le)
  · rintro ⟨C,h⟩
    apply growthExponentNative50 (C := C*(a+1)^r)
    intro n
    have le : a*n+1 ≤ (a+1)*(n+1) := by
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
      omega
    exact ((lo n).trans (h _)).trans
      ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left le r)).trans_eq (by rw [mul_pow,mul_assoc]))

theorem normalizedInitialBoundNative58 {σ ι : Type*} [Fintype σ] [Fintype ι]
    (K : Type*) [Field K] (m : ι → σ →₀ ℕ) (rank : ℕ → ℕ) (d a b t c r : ℕ)
    (lo : ∀ n, (n+1)^d ≤ rank (a*n))
    (hi : ∀ n, rank n ≤ t*(b*n+1)^d)
    (upper : ∀ n, rank n ≤ Nat.card {e : σ →₀ ℕ //
        (∀ x, e x ≤ n) ∧ ∀ i, ¬ m i ≤ e})
    (lower : ∀ n, Nat.card {e : σ →₀ ℕ //
        (∀ x, e x ≤ n) ∧ ∀ i, ¬ m i ≤ e} ≤ rank (c*n)) :
    ringKrullDim (MvPolynomial σ K ⧸ initialSpanNative38 K m) ≤ (r : WithBot ℕ∞) ↔ d ≤ r :=
  (filterGrowthNative54 K m r c rank upper lower).trans
    (normalizedGrowthNative58 rank d a b t r lo hi).symm

#print axioms normalizedInitialBoundNative58
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
