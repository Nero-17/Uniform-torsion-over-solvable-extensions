import Mathlib

open Filter Topology Polynomial

namespace Q473Plus.Hilbert

private theorem shifted_limit (p : Polynomial ℝ) (r : ℕ) (hp : p.natDegree ≤ r)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (c : ℝ) :
    Tendsto (fun n => p.eval ((m n : ℝ) + c) / (m n : ℝ)^r)
      atTop (𝓝 (p.coeff r)) := by
  have hx : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hi : Tendsto (fun n => (m n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hx
  have hs : Tendsto (fun n => 1 + c * (m n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hi.const_mul c)
  have he (x : ℝ) : p.eval x = ∑ i ∈ Finset.range (r+1), p.coeff i * x^i := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    refine Finset.sum_subset ?_ ?_
    · intro i h
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp h)).trans hp))
    · intro i _ h
      have hz : p.coeff i = 0 := by simpa [Polynomial.mem_support_iff] using h
      simp [hz]
  have hl : Tendsto (fun n => ∑ i ∈ Finset.range (r+1),
      p.coeff i * (1 + c * (m n : ℝ)⁻¹)^i * ((m n : ℝ)⁻¹)^(r-i))
      atTop (𝓝 (∑ i ∈ Finset.range (r+1), p.coeff i * (1 : ℝ)^i * (0 : ℝ)^(r-i))) := by
    apply tendsto_finsetSum
    intro i _
    exact ((hs.pow i).const_mul (p.coeff i)).mul (hi.pow (r-i))
  have hz : (∑ i ∈ Finset.range (r+1), p.coeff i * (1 : ℝ)^i * (0 : ℝ)^(r-i)) =
      p.coeff r := by
    rw [Finset.sum_range_succ]
    have hzero : (∑ i ∈ Finset.range r, p.coeff i * (1 : ℝ)^i * (0 : ℝ)^(r-i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i h
      simp [zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp h)).ne']
    rw [hzero]
    simp
  rw [hz] at hl
  refine hl.congr' ?_
  filter_upwards [hx.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  change (0 : ℝ) < m n at hn
  rw [he, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro i h
  have hir := Nat.le_of_lt_succ (Finset.mem_range.mp h)
  have hpow : (m n : ℝ)^r = (m n : ℝ)^i * (m n : ℝ)^(r-i) := by
    rw [← pow_add, Nat.add_sub_of_le hir]
  rw [hpow, show 1 + c * (m n : ℝ)⁻¹ = ((m n : ℝ) + c) / m n by
    field_simp, div_pow, inv_pow]
  ring

theorem coeff_of_shift_squeeze (p a : Polynomial ℝ) (r : ℕ) (hp : p.natDegree ≤ r)
    (ha : a.natDegree ≤ r) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (t d : ℕ)
    (h : ∀ᶠ n in atTop, (d : ℝ) * a.eval ((m n : ℝ) - t) ≤ p.eval (m n : ℝ) ∧
      p.eval (m n : ℝ) ≤ (d : ℝ) * a.eval ((m n : ℝ) + t)) :
    p.coeff r = (d : ℝ) * a.coeff r := by
  have hp' := shifted_limit p r hp m hm 0
  simp only [add_zero] at hp'
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto hp'
      ((shifted_limit a r ha m hm t).const_mul (d : ℝ)) ?_
    filter_upwards [h] with n hn
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hn.2
      (show (0 : ℝ) ≤ (m n : ℝ)^r by positivity)
  · refine le_of_tendsto_of_tendsto
      ((shifted_limit a r ha m hm (-(t : ℝ))).const_mul (d : ℝ)) hp' ?_
    filter_upwards [h] with n hn
    simpa only [mul_div_assoc, sub_eq_add_neg] using div_le_div_of_nonneg_right hn.1
      (show (0 : ℝ) ≤ (m n : ℝ)^r by positivity)

end Q473Plus.Hilbert
