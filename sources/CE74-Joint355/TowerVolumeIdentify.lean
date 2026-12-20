import TowerOrbitGradedVolume
open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
theorem tower_volume_identify {ι : Type} {r : ℕ} {m : ℕ → ℕ}
    {X : ∀ k, Resolution ι (m k)} {W : Type} [Field W] [Algebra ℂ W] {v t : ℝ}
    (charts : RegularSectionCharts r m X W v)
    (ht : Tendsto (fun k => ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
      finrank ℂ (X k).regular) atTop (𝓝 t)) : v = t := by
  cases charts with
  | charts res localData C cost φ mono top =>
    exact tendsto_nhds_unique top (ht.comp mono.tendsto_atTop)
end Q473Plus.Cad
