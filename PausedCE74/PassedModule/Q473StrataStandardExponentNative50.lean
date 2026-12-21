import Q473StrataStandardGrowthNative46
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked

theorem growthExponentNative50 {d r C : ℕ}
    (h : ∀ n : ℕ, (n + 1)^d ≤ C * (n + 1)^r) : d ≤ r := by
  by_contra! hd
  have hp : 0 < (C + 1)^r := pow_pos (Nat.succ_pos C) _
  have ht : C * (C + 1)^r < (C + 1)^(r + 1) := by
    rw [pow_succ,mul_comm ((C + 1)^r)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self C) hp
  exact (not_lt_of_ge (h C)) (ht.trans_le (Nat.pow_le_pow_right (Nat.succ_pos C) hd))

theorem standardExponentNative50 {σ ι : Type*} [Fintype σ] [Fintype ι]
    (m : ι → σ →₀ ℕ) (r c d : ℕ)
    (hr : ∀ S : Finset σ, (∀ i, ¬ (m i).support ⊆ S) → S.card ≤ r)
    (lower : ∀ n : ℕ, (n + 1)^d ≤ Nat.card {e : σ →₀ ℕ //
      (∀ x, e x ≤ c*n+c) ∧ (∀ i, ¬ m i ≤ e)}) : d ≤ r := by
  obtain ⟨C,upper⟩ := standardGrowthNative46 m r hr
  apply growthExponentNative50 (C := C * (c+1)^r)
  intro n
  have h : c*n+c+1 ≤ (c+1)*(n+1) := by
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    omega
  exact ((lower n).trans (upper _)).trans
    ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left h r)).trans_eq (by rw [mul_pow,mul_assoc]))

#print axioms standardExponentNative50
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
