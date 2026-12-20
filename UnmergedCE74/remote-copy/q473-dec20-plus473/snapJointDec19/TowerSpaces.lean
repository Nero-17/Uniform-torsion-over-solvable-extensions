import TowerRestriction
import Q473Plus.Volume.AtlasCost

open Filter Topology Module Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

theorem tower_resolution_loss {ι : Type} [Fintype ι] {r : ℕ} {m : ℕ → ℕ}
    (hm : Tendsto (fun k => (m k : ℝ)) atTop atTop)
    (X : ∀ k, Resolution ι (m k))
    (scale : ℕ → ℝ) (positive : ∀ k, 0 ≤ scale k)
    {base volume : ℝ}
    (hs : Tendsto (fun k => scale k * finrank ℂ ((X k).A)) atTop (𝓝 base))
    (upper : ∀ t : ℝ, volume < t → ∀ᶠ k in atTop,
      scale k * finrank ℂ (X k).regular ≤ t)
    (weight : ι → ℝ) (mass : ι → ℕ) (coeff : ι → Fin r → ℝ)
    (hilbert : ∀ᶠ k in atTop, ∀ v,
      scale k * m k * finrank ℂ ((X k).B v).sections ≤
        weight v * (mass v : ℝ) +
          ∑ j : Fin r, coeff v j * (m k : ℝ)⁻¹ ^ (j.val + 1)) :
    base - (∑ v, weight v * (mass v : ℝ)) ≤ volume := by
  refine tower_restriction_loss hm (fun k => (X k).data) scale positive ?_ upper weight mass coeff hilbert
  simpa only [Resolution.source_rank] using hs

theorem original_tower_of_resolutions {G : Type} [Group G] {ι : Type} [Fintype ι]
    (T : ℕ → Subgroup G) (anti : Antitone T) (b : ℕ)
    (finiteIndex : ∀ j, 0 < (T j).index)
    (mass : ℕ → ι → ℕ) (weight : ι → ℝ) (volume : ℕ → ℝ)
    {c : ℝ} (hc : 0 < c)
    (small : ∀ v, Tendsto (fun j => (mass j v : ℝ) /
      ((T j).comap (T b).subtype).index) atTop (𝓝 0))
    {r : ℕ} {m : ℕ → ℕ} (hm : Tendsto (fun k => (m k : ℝ)) atTop atTop)
    (X : ℕ → ∀ k, Resolution ι (m k))
    (scale : ℕ → ℝ) (positive : ∀ k, 0 ≤ scale k)
    (hs : ∀ᶠ n in atTop, Tendsto (fun k => scale k * finrank ℂ ((X n k).A))
      atTop (𝓝 ((((T n).comap (T b).subtype).index : ℝ) * c)))
    (upper : ∀ᶠ n in atTop, ∀ t : ℝ, volume n < t → ∀ᶠ k in atTop,
      scale k * finrank ℂ (X n k).regular ≤ t)
    (coeff : ℕ → ι → Fin r → ℝ)
    (hilbert : ∀ᶠ n in atTop, ∀ᶠ k in atTop, ∀ v,
      scale k * m k * finrank ℂ ((X n k).B v).sections ≤
        weight v * (mass n v : ℝ) +
          ∑ j : Fin r, coeff n v j * (m k : ℝ)⁻¹ ^ (j.val + 1)) :
    0 < c / (2 * ((T b).index : ℝ)) ∧
      ∀ᶠ j in atTop, c / (2 * ((T b).index : ℝ)) * (T j).index ≤ volume j := by
  refine original_tower_of_restrictions T anti b finiteIndex mass weight volume hc small hm
    (fun n k => (X n k).data) scale positive ?_ upper coeff hilbert
  simpa only [Resolution.source_rank] using hs

end Q473Plus.Cad
