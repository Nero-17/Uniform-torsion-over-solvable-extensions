import TowerIndex
import TowerVolumeInfimum
open Filter Topology
namespace Q473Plus.Cad

theorem tower_section_loss (a b e : ℕ → ℝ) (v d w : ℝ)
    (upper : ∀ t : ℝ, v < t → ∀ᶠ k in atTop, a k ≤ t)
    (comparison : ∀ᶠ k in atTop, b k ≤ a k + e k)
    (growth : ∀ t : ℝ, t < d → ∀ N : ℕ, ∃ k ≥ N, t < b k)
    (loss : ∀ t : ℝ, w < t → ∀ᶠ k in atTop, e k ≤ t) :
    d - w ≤ v := by
  by_contra! h
  let δ := (d - w - v) / 3
  have hδ : 0 < δ := by unfold δ; linarith
  have hB := (upper (v + δ) (by linarith)).and
    (comparison.and (loss (w + δ) (by linarith)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hB
  obtain ⟨k, hk, hbk⟩ := growth (v + δ + (w + δ)) (by unfold δ; linarith) N
  obtain ⟨ha, hc, he⟩ := hN k hk
  linarith

theorem tower_volume_from_sections {G : Type} [Group G] {ι : Type} [Fintype ι]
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
    (loss : ∀ᶠ j in atTop, ∀ t : ℝ, (∑ v, weight v * (mass j v : ℝ)) < t →
      ∀ᶠ k in atTop, e j k ≤ t) :
    0 < c / (2 * ((T b).index : ℝ)) ∧
      ∀ᶠ j in atTop, c / (2 * ((T b).index : ℝ)) * (T j).index ≤ volume j := by
  apply original_tower_volume T anti b finiteIndex mass weight volume hc small
  filter_upwards [comparison, growth, loss] with j hj hg hl
  exact tower_section_loss (a j) (u j) (e j) _ _ _ (upper j) hj hg hl
end Q473Plus.Cad
