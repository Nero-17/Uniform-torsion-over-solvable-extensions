import TowerVolumeIdentify
open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
theorem tower_volume_infimum {ι : Type} {r : ℕ} {m : ℕ → ℕ}
    {X : ∀ k, Resolution ι (m k)} {W : Type} [Field W] [Algebra ℂ W] {v : ℝ}
    (charts : RegularSectionCharts r m X W v)
    (upper : ∀ t : ℝ, v < t → ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X k).regular ≤ t) :
    v = sInf {t : ℝ | ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X k).regular ≤ t} := by
  cases charts with
  | charts res localData C cost φ mono top =>
    let S := {t : ℝ | ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X k).regular ≤ t}
    have lower : ∀ t ∈ S, v ≤ t := by
      intro t ht
      exact le_of_tendsto top (mono.tendsto_atTop.eventually ht)
    have ne : S.Nonempty := ⟨v+1, upper _ (by linarith)⟩
    change v = sInf S
    refine le_antisymm (le_csInf ne lower) ?_
    by_contra! bad
    obtain ⟨t, ht, hlt⟩ := exists_between bad
    exact hlt.not_ge (csInf_le (show BddBelow S from ⟨v, lower⟩) (show t ∈ S from upper t ht))
end Q473Plus.Cad
