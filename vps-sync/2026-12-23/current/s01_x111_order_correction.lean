import Mathlib

namespace Q473.OrderCorrection111

theorem log_order (m : ℕ) (hm : 0 < m) (S : Finset ℕ)
    (prime : ∀ p ∈ S, Nat.Prime p) (cover : m.primeFactors ⊆ S) :
    Real.log (m : ℝ) = ∑ p ∈ S, (padicValNat p m : ℝ) * Real.log p := by
  have fac : m = ∏ p ∈ S, p ^ m.factorization p := by
    refine (Nat.prod_primeFactors_pow_factorization hm.ne').trans ?_
    apply Finset.prod_subset cover
    intro p _ hp
    have hz : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    rw [hz, pow_zero]
  have castfac : (m : ℝ) = ∏ p ∈ S, (p : ℝ) ^ m.factorization p := by
    exact_mod_cast fac
  rw [castfac, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Real.log_pow, Nat.factorization_def m (prime p hp), Nat.padicValNat_def]
  · intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (prime p hp).ne_zero)

theorem order_correction (M q N : ℕ → ℕ) (a : ℕ → ℚ) (S : Finset ℕ)
    (pos : ∀ h, 0 < M h) (prime : ∀ p ∈ S, Nat.Prime p)
    (cover : ∀ h, (M h).primeFactors ⊆ S)
    (period : ∀ p ∈ S, 0 < q p)
    (step : ∀ p ∈ S, ∀ h : ℕ, N p ≤ h →
      (padicValNat p (M (h + q p)) : ℚ) - padicValNat p (M h) =
      ((2 : ℚ) ^ q p - 1) * a p * 2 ^ h) :
    ∃ c : ℕ → ℕ → ℚ, (∀ p ∈ S, Function.Periodic (c p) (q p)) ∧
      ∃ H : ℕ, ∀ h ≥ H,
        (∀ p ∈ S, (padicValNat p (M h) : ℚ) = a p * 2 ^ h + c p h) ∧
        Real.log (M h : ℝ) - (∑ p ∈ S, (a p : ℝ) * Real.log p) * 2 ^ h =
          ∑ p ∈ S, (c p h : ℝ) * Real.log p := by
  let d := fun p h => (padicValNat p (M h) : ℚ) - a p * 2 ^ h
  have shift (p : ℕ) (hp : p ∈ S) (h : ℕ) (hh : N p ≤ h) :
      d p (h + q p) = d p h := by
    dsimp [d]
    rw [pow_add]
    linear_combination step p hp h hh
  let c := fun p h => d p (h + N p * q p)
  refine ⟨c, ?_, S.sup N, ?_⟩
  · intro p hp h
    dsimp only [c]
    rw [Nat.add_right_comm h (q p) (N p * q p)]
    exact shift p hp _ (le_trans (Nat.le_mul_of_pos_right _ (period p hp))
      (Nat.le_add_left _ _))
  intro h hh
  have localEq (p : ℕ) (hp : p ∈ S) :
      (padicValNat p (M h) : ℚ) = a p * 2 ^ h + c p h := by
    have hn : N p ≤ h := le_trans (Finset.le_sup hp) hh
    have iterate (k : ℕ) : d p (h + k * q p) = d p h := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc, shift p hp _ (hn.trans (Nat.le_add_right _ _)), ih]
    change _ = _ + d p (h + N p * q p)
    rw [iterate]
    dsimp [d]
    ring
  refine ⟨localEq, ?_⟩
  rw [log_order _ (pos h) S prime (cover h), Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have e := congrArg (fun z : ℚ => (z : ℝ)) (localEq p hp)
  push_cast at e
  rw [e]
  ring

end Q473.OrderCorrection111
