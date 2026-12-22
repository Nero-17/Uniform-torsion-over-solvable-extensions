import Q473Plus.Volume.Loss

open Filter Topology

namespace Q473Plus.Volume

/-- Take the tower limit only after the fixed-level volume estimate. -/
theorem tower_fixed_proportion {ι : Type} [Fintype ι]
    {degree index : ℕ → ℕ} {base : ℕ} {c : ℝ} {volume : ℕ → ℝ}
    (mass : ℕ → ι → ℕ) (weight : ι → ℝ)
    (hc : 0 < c) (hb : 0 < base)
    (hd : ∀ᶠ n in atTop, 0 < degree n)
    (hi : ∀ᶠ n in atTop, index n = degree n * base)
    (hm : ∀ v, Tendsto (fun n => (mass n v : ℝ) / degree n) atTop (𝓝 0))
    (hl : ∀ᶠ n in atTop, (degree n : ℝ) * c -
      (∑ v, weight v * (mass n v : ℝ)) ≤ volume n) :
    0 < c / (2 * (base : ℝ)) ∧
      ∀ᶠ n in atTop, c / (2 * (base : ℝ)) * index n ≤ volume n := by
  have hbase : 0 < (base : ℝ) := by exact_mod_cast hb
  refine ⟨by positivity, ?_⟩
  have hsum : Tendsto (fun n => ∑ v, weight v * ((mass n v : ℝ) / degree n))
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ
      (fun v _ => (hm v).const_mul (weight v))
  filter_upwards [hd, hi, hl, hsum.eventually (gt_mem_nhds (half_pos hc))]
    with n hn hin hvol hsmall
  have hdeg : 0 < (degree n : ℝ) := by exact_mod_cast hn
  have hloss : (∑ v, weight v * (mass n v : ℝ)) < c / 2 * degree n := by
    apply (div_lt_iff₀ hdeg).mp
    rw [Finset.sum_div]
    simpa only [mul_div_assoc] using hsmall
  rw [hin, Nat.cast_mul]
  calc
    _ = c / 2 * degree n := by field_simp
    _ ≤ volume n := by linarith

end Q473Plus.Volume
