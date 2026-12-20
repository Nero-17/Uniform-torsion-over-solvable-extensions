import TowerVolumeInfimum
open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

theorem tower_vol24_peak {ι : Type} {r : ℕ} {m : ℕ → ℕ}
    {X : ∀ k, Resolution ι (m k)} {W : Type} [Field W] [Algebra ℂ W] {v : ℝ}
    (charts : RegularSectionCharts r m X W v)
    (L : ℕ → ℕ) (same : ∀ᶠ k in atTop, L k = finrank ℂ (X k).regular) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧
      Tendsto (fun j => ((r+1).factorial : ℝ) /
        (m (sub j) : ℝ)^(r+1) * L (sub j)) atTop (𝓝 v) := by
  cases charts with
  | charts res localData C cost φ mono top =>
    refine ⟨φ, mono, top.congr' ?_⟩
    filter_upwards [mono.tendsto_atTop.eventually same] with j hj
    change L (φ j) = finrank ℂ (X (φ j)).regular at hj
    rw [hj]

theorem tower_vol24_positive_peak {ι : Type} {r : ℕ} {m : ℕ → ℕ}
    {X : ∀ k, Resolution ι (m k)} {W : Type} [Field W] [Algebra ℂ W] {v : ℝ}
    (charts : RegularSectionCharts r m X W v)
    (upper : ∀ t : ℝ, v < t → ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X k).regular ≤ t)
    (L : ℕ → ℕ) (same : ∀ᶠ k in atTop, L k = finrank ℂ (X k).regular)
    {c : ℝ} (hc : 0 < c) (big : ∀ N : ℕ, ∃ k ≥ N,
      c ≤ ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * L k) :
    0 < v ∧ ∃ sub : ℕ → ℕ, StrictMono sub ∧
      Tendsto (fun j => ((r+1).factorial : ℝ) /
        (m (sub j) : ℝ)^(r+1) * L (sub j)) atTop (𝓝 v) := by
  refine ⟨hc.trans_le ?_, tower_vol24_peak charts L same⟩
  by_contra! bad
  obtain ⟨t, ht, htc⟩ := exists_between bad
  obtain ⟨N, hN⟩ := eventually_atTop.1 (same.and (upper t ht))
  obtain ⟨k, hk, hl⟩ := big N
  rw [(hN k hk).1] at hl
  exact htc.not_ge (hl.trans (hN k hk).2)

#print axioms tower_vol24_positive_peak
end Q473Plus.Cad
