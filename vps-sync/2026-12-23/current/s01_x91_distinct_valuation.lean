import Mathlib

namespace Q473.X91

theorem distinct_valuation {ι : Type*} (s : Finset ι) (p e : ι → ℕ)
    (hp : ∀ i ∈ s, (p i).Prime) (inj : Set.InjOn p ↑s) (i : ι) (hi : i ∈ s) :
    padicValNat (p i) (∏ j ∈ s, p j ^ e j) = e i := by
  classical
  have hn : ∀ j ∈ s, p j ^ e j ≠ 0 := fun j hj => pow_ne_zero _ (hp j hj).ne_zero
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ (hp i hi),
    Nat.factorization_prod_apply hn, Finset.sum_eq_single_of_mem i hi]
  · rw [(hp i hi).factorization_pow, Finsupp.single_eq_same]
  · intro j hj hji
    have h : p j ≠ p i := fun he => hji (inj hj hi he)
    rw [(hp j hj).factorization_pow]
    simp [Finsupp.single_apply, h, Ne.symm h]

theorem phase_three (p : ℕ) (hp : p.Prime) (r : ℤ) (h : ℕ)
    (hn : 0 ≤ 4*r*2^h - 6 + (if h % 3 = 1 then (1 : ℤ) else 0)) :
    (padicValNat p (p ^ (4*r*2^h - 6 + (if h % 3 = 1 then (1 : ℤ) else 0)).toNat) : ℤ)
      - (4*r*2^h - 6) = 1 ↔ ∃ k : ℕ, h = 3*k + 1 := by
  have val (n : ℕ) : padicValNat p (p ^ n) = n := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp, hp.factorization_pow,
      Finsupp.single_eq_same]
  rw [val, Int.toNat_of_nonneg hn, add_sub_cancel_left]
  constructor
  · intro he
    refine ⟨h / 3, ?_⟩
    split at he <;> omega
  · rintro ⟨k, hk⟩
    rw [if_pos (show h % 3 = 1 by omega)]

end Q473.X91
