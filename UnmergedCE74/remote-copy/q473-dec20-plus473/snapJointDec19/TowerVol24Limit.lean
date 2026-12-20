import TowerVolumeInfimum
open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

theorem tower_vol24_limit {ι : Type} {r : ℕ} {m : ℕ → ℕ}
    {X : ℕ → ∀ k, Resolution ι (m k)}
    {W : ℕ → Type} [∀ n, Field (W n)] [∀ n, Algebra ℂ (W n)]
    {v : ℕ → ℝ} (charts : ∀ n, RegularSectionCharts r m (X n) (W n) (v n))
    (upper : ∀ n, ∀ t : ℝ, v n < t → ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t)
    (d : ℕ → ℕ) {c : ℝ} (hc : 0 < c)
    (lower : ∀ᶠ n in atTop, c ≤ v n / (d n : ℝ)) :
    0 < liminf (fun n => ENNReal.ofReal
      (sInf {t : ℝ | ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t} /
        (d n : ℝ))) atTop := by
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hc) ?_
  apply le_sSup
  change ∀ᶠ n in atTop, ENNReal.ofReal c ≤ ENNReal.ofReal
    (sInf {t : ℝ | ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t} /
      (d n : ℝ))
  filter_upwards [lower] with n hn
  rw [← tower_volume_infimum (charts n) (upper n)]
  exact ENNReal.ofReal_le_ofReal hn

#print axioms tower_vol24_limit
end Q473Plus.Cad
