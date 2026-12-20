import TowerMarkedLoss
import TowerIndex
import TowerVolumeInfimum
open Filter Topology
namespace Q473Plus.Cad

theorem tower_volume_from_marked_sections {G : Type} [Group G] {ι : Type} [Fintype ι]
    (T : ℕ → Subgroup G) (anti : Antitone T) (b : ℕ)
    (finiteIndex : ∀ j, 0 < (T j).index)
    (mass : ℕ → ι → ℕ) (weight : ι → ℝ) (volume : ℕ → ℝ)
    {c : ℝ} (hc : 0 < c)
    (small : ∀ v, Tendsto (fun j => (mass j v : ℝ) /
      ((T j).comap (T b).subtype).index) atTop (𝓝 0))
    (a u e : ℕ → ℕ → ℝ)
    (upper : ∀ j t, volume j < t → ∀ᶠ k in atTop, a j k ≤ t)
    (comparison : ∀ᶠ j in atTop, ∀ᶠ k in atTop, u j k ≤ a j k + e j k)
    (growth : ∀ᶠ j in atTop, ∀ t : ℝ, t < (((T j).comap (T b).subtype).index : ℝ) * c →
      ∀ N : ℕ, ∃ k ≥ N, t < u j k)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (p : ℕ → ι → Polynomial ℝ) (r : ℕ) (scale : ℝ)
    (deg : ∀ᶠ j in atTop, ∀ i, (p j i).natDegree ≤ r)
    (cost : ∀ᶠ j in atTop, ∀ᶠ k in atTop,
      e j k ≤ ∑ i, scale * ((p j i).eval (m k : ℝ) / (m k : ℝ)^r))
    (coefficient : ∀ᶠ j in atTop, ∀ i,
      scale * (p j i).coeff r ≤ weight i * (mass j i : ℝ)) :
    0 < c / (2 * ((T b).index : ℝ)) ∧
      ∀ᶠ j in atTop, c / (2 * ((T b).index : ℝ)) * (T j).index ≤ volume j := by
  apply original_tower_volume T anti b finiteIndex mass weight volume hc small
  filter_upwards [comparison, growth, deg, cost, coefficient] with j hj hg hd he hc'
  exact tower_marked_loss hm (p j) r hd (a j) (u j) (e j) _ _ scale weight (mass j)
    (upper j) hj hg he hc'
end Q473Plus.Cad
