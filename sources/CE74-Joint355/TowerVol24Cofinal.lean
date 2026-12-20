import TowerAtlasSubsequence

open Filter Topology
namespace Q473Plus.Cad

theorem tower_cofinal_cost {a u : ℕ → ℝ} {m : ℕ → ℕ}
    {v d : ℝ} (hm : Tendsto m atTop atTop)
    {ι : Type} [Fintype ι] (p : ι → Polynomial ℝ) (r : ℕ) (scale : ℝ)
    (deg : ∀ i, (p i).natDegree ≤ r)
    (h : ∀ᶠ k in atTop, u k ≤ a k + ∑ i, scale * ((p i).eval (m k : ℝ) / (m k : ℝ)^r))
    (hu : ∀ t : ℝ, t < d → ∃ᶠ k in atTop, t < u k)
    (ha : ∀ t : ℝ, v < t → ∀ᶠ k in atTop, a k ≤ t) :
    d - (∑ i, scale * (p i).coeff r) ≤ v := by
  have lim : Tendsto (fun k => ∑ i, scale * ((p i).eval (m k : ℝ) / (m k : ℝ)^r))
      atTop (𝓝 (∑ i, scale * (p i).coeff r)) := by
    apply tendsto_finsetSum
    intro i _
    exact (tower_poly_normalized hm (p i) r (deg i)).const_mul scale
  by_contra! bad
  obtain ⟨b, vb, bd⟩ := exists_between bad
  obtain ⟨t, bt, td⟩ := exists_between (lt_sub_iff_add_lt.mp bd)
  have upper : ∀ᶠ k in atTop, u k ≤ t := by
    filter_upwards [h, ha b vb, lim.eventually (gt_mem_nhds
      (show (∑ i, scale * (p i).coeff r) < t - b by linarith))] with k hk hak hpk
    exact hk.trans ((add_le_add hak (le_of_lt hpk)).trans (by linarith))
  exact (hu t td) (upper.mono fun k hk => not_lt.mpr hk)

theorem tower_cofinal_section_cost {m H K : ℕ → ℕ} {v d : ℝ}
    (hm : Tendsto m atTop atTop) {ι : Type} [Fintype ι]
    (B : ℕ → ι → ℕ) (p : ι → Polynomial ℝ) (r : ℕ)
    (deg : ∀ i, (p i).natDegree ≤ r)
    (hilbert : ∀ i, ∀ᶠ k in atTop, (B k i : ℝ) = (p i).eval (m k : ℝ))
    (cost : ∀ᶠ k in atTop, H k ≤ K k + m k * ∑ i, B k i)
    (hu : ∀ t : ℝ, t < d → ∃ᶠ k in atTop,
      t < ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * H k)
    (ha : ∀ t : ℝ, v < t → ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * K k ≤ t) :
    d - (∑ i, ((r+1).factorial : ℝ) * (p i).coeff r) ≤ v := by
  refine tower_cofinal_cost
    (a := fun k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * K k)
    (u := fun k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * H k)
    hm p r ((r+1).factorial : ℝ) deg ?_ hu ha
  filter_upwards [cost, hm.eventually (eventually_gt_atTop 0),
    Filter.eventually_all.mpr hilbert] with k hc hk hp
  simpa only [hp] using tower_normalized_cost r (m k) (H k) (K k) (B k) hk hc

#print axioms tower_cofinal_section_cost
end Q473Plus.Cad
