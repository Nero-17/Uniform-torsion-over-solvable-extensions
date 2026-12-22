import TowerMarkedLoss

open Filter Topology
namespace Q473Plus.Cad

/-- The generic length of a marked pullback uses ramification times residue
degree. Take the section-degree limit at each level before the tower limit. -/
theorem tower_dvr_mass_lower {ι : Type} [Fintype ι]
    {C : ℕ → ι → Type} (marked : ∀ n i, Finset (C n i))
    (e deg : ∀ n i, C n i → ℕ)
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (small : ∀ i, Tendsto (fun n =>
      ((∑ x ∈ marked n i, e n i x * deg n i x : ℕ) : ℝ) / (d n : ℝ)) atTop (𝓝 0))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (p : ℕ → ι → Polynomial ℝ) (r : ℕ)
    (degree : ∀ n i, (p n i).natDegree ≤ r)
    (a b loss : ℕ → ℕ → ℝ) (volume : ℕ → ℝ)
    (base c : ℝ) (positive : 0 < base) (weight : ι → ℝ)
    (upper : ∀ n t, volume n < t → ∀ᶠ k in atTop, a n k ≤ t)
    (comparison : ∀ n, ∀ᶠ k in atTop, b n k ≤ a n k + loss n k)
    (growth : ∀ n t, t < (d n : ℝ) * base → ∀ N : ℕ, ∃ k ≥ N, t < b n k)
    (cost : ∀ n, ∀ᶠ k in atTop, loss n k ≤
      ∑ i, c * ((p n i).eval (m k : ℝ) / (m k : ℝ)^r))
    (coefficient : ∀ n i, c * (p n i).coeff r = weight i *
      ((∑ x ∈ marked n i, e n i x * deg n i x : ℕ) : ℝ)) :
    ∀ᶠ n in atTop, base / 2 ≤ volume n / (d n : ℝ) := by
  let mass (n : ℕ) (i : ι) := ∑ x ∈ marked n i, e n i x * deg n i x
  have bound (n : ℕ) := tower_marked_loss hm (p n) r (degree n)
    (a n) (b n) (loss n) (volume n) ((d n : ℝ) * base) c weight (mass n)
    (upper n) (comparison n) (growth n) (cost n) (fun i => (coefficient n i).le)
  have lim : Tendsto (fun n => ∑ i, weight i * ((mass n i : ℝ) / (d n : ℝ)))
      atTop (𝓝 (∑ i, weight i * (0 : ℝ))) := by
    apply tendsto_finsetSum
    intro i _
    exact (small i).const_mul (weight i)
  have threshold : (∑ i, weight i * (0 : ℝ)) < base / 2 := by
    simpa using half_pos positive
  filter_upwards [lim.eventually (gt_mem_nhds threshold)] with n h
  have hn : 0 < (d n : ℝ) := by exact_mod_cast hd n
  change (∑ i, weight i * ((mass n i : ℝ) / (d n : ℝ))) < base / 2 at h
  simp only [← mul_div_assoc, ← Finset.sum_div] at h
  apply (le_div_iff₀ hn).2
  linarith only [bound n, (div_lt_iff₀ hn).1 h]

end Q473Plus.Cad
