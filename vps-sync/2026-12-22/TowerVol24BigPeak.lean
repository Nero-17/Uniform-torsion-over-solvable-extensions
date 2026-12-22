import TowerVol24Big
import TowerVol24PeakBase
open Filter Topology
namespace Q473Plus.Cad

theorem tower_vol24_big_peak {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (r : ℕ) {d : ℕ} (hd : 0 < d) (L U R : ℕ → ℕ)
    (compare : ∀ᶠ k in atTop, U k ≤ d * (L k + R k))
    (bound : ∃ C : ℝ, ∀ᶠ k in atTop,
      ((d * R k : ℕ) : ℝ) ≤ C * (m k : ℝ)^r)
    {c : ℝ} (hc : 0 < c)
    (big : ∃ᶠ k in atTop, c ≤
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * U k)
    (bounded : ∃ M : ℝ, ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * L k ≤ M) :
    ∃ base : ℝ, 0 < base ∧ ∃ sub : ℕ → ℕ, StrictMono sub ∧
      Tendsto (fun j => ((r+1).factorial : ℝ) /
        (m (sub j) : ℝ)^(r+1) * L (sub j)) atTop (𝓝 base) := by
  have freq := tower_vol24_big hm r hd L U R compare bound hc big
  refine tower_vol24_peak_base (m := m) r L bounded
    (show 0 < c / (2 * (d : ℝ)) by positivity) ?_
  intro N
  by_contra absent
  apply freq
  filter_upwards [eventually_ge_atTop N] with k hk
  exact fun h => absent ⟨k, hk, h⟩

#print axioms tower_vol24_big_peak
end Q473Plus.Cad
