import Mathlib

namespace Q473.BCH2194

variable {ι : Type*} {ℓ : ℕ} [Fact ℓ.Prime]

theorem block_bound (n : ℕ) : multiplicity ℓ n.factorial ≤ n := by
  exact multiplicity_factorial_le ℓ n

theorem denominator_bound (s : Finset ι) (r t : ι → ℕ) (j : ℕ)
    (hj : ∑ i ∈ s, (r i + t i) = j) :
    multiplicity ℓ (∏ i ∈ s, ((r i).factorial * (t i).factorial)) ≤ j := by
  classical
  subst j
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (r a).factorial ≠ 0 := (Nat.factorial_pos _).ne'
    have h2 : (t a).factorial ≠ 0 := (Nat.factorial_pos _).ne'
    have h3 : (∏ i ∈ s, ((r i).factorial * (t i).factorial)) ≠ 0 := by
      exact Finset.prod_ne_zero_iff.mpr fun i _ =>
        mul_ne_zero (Nat.factorial_pos _).ne' (Nat.factorial_pos _).ne'
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Nat.multiplicity_mul (mul_ne_zero h1 h2) h3, Nat.multiplicity_mul h1 h2]
    exact Nat.add_le_add (Nat.add_le_add (block_bound (ℓ := ℓ) _) (block_bound (ℓ := ℓ) _)) ih

end Q473.BCH2194
