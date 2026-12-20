import Q473Plus.Volume.Hyperplane

open Filter Module
namespace Q473Plus.Volume

theorem hilbert_upper_power {r : ℕ} (p : Polynomial ℝ) (hd : p.natDegree ≤ r)
    {x : ℝ} (hx : 1 ≤ x) :
    p.eval x ≤ (∑ j ∈ Finset.range (r+1), |p.coeff j|) * x ^ r := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hjr : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  exact (mul_le_mul_of_nonneg_right (le_abs_self (p.coeff j)) (pow_nonneg hx0 j)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hjr) (abs_nonneg _))

/-- The same coefficient sum bounds both the cost of a twist and the
comparison space. The threshold is the Hilbert threshold of this member. -/
theorem hyperplane_hilbert_loss {A B H : ℕ → Type}
    [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, Module ℂ (B k)]
    [∀ k, AddCommGroup (H k)] [∀ k, Module ℂ (H k)]
    (bounds : ∀ k, finrank ℂ (A k) ≤ finrank ℂ (B k) ∧
      finrank ℂ (B k) ≤ finrank ℂ (A k) + finrank ℂ (H k))
    {r : ℕ} (p : Polynomial ℝ) (hd : p.natDegree ≤ r)
    (m : ℕ → ℕ) (hm : ∀ k, 0 < m k)
    (hilbert : ∀ᶠ k in atTop, (finrank ℂ (H k) : ℝ) = p.eval (m k : ℝ)) :
    ∀ᶠ k in atTop, 0 ≤ (finrank ℂ (B k) : ℝ) - finrank ℂ (A k) ∧
      (finrank ℂ (B k) : ℝ) - finrank ℂ (A k) ≤ finrank ℂ (H k) ∧
      (finrank ℂ (H k) : ℝ) ≤ (∑ j ∈ Finset.range (r+1), |p.coeff j|) * (m k : ℝ) ^ r := by
  filter_upwards [hilbert] with k hk
  refine ⟨sub_nonneg.mpr (Nat.cast_le.mpr (bounds k).1), ?_, ?_⟩
  · rw [sub_le_iff_le_add, add_comm]
    exact_mod_cast (bounds k).2
  · rw [hk]
    apply hilbert_upper_power p hd
    exact_mod_cast (show 1 ≤ m k from hm k)

end Q473Plus.Volume

