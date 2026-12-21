import Q473VolumeSharpJointMarkedRetained
open Filter Topology
namespace Q473Plus.Cad

theorem volume_exact_gap_real_sInf
    (peak cost f : ℕ → ℝ) (m : ℕ → ℕ) (a b : ℝ)
    (hp : Tendsto peak atTop (𝓝 a)) (hc : Tendsto cost atTop (𝓝 b))
    (hm : Tendsto m atTop atTop)
    (hgap : ∀ᶠ k in atTop, peak k - cost k ≤ f (m k))
    (hne : {x : ℝ | ∀ᶠ j in atTop, f j ≤ x}.Nonempty) :
    a - b ≤ sInf {x : ℝ | ∀ᶠ j in atTop, f j ≤ x} := by
  apply le_csInf hne
  intro x hx
  change ∀ᶠ j in atTop, f j ≤ x at hx
  have hbound : ∀ᶠ k in atTop, peak k - cost k ≤ x := by
    filter_upwards [hgap, hm.eventually hx] with k hk hxk
    exact hk.trans hxk
  exact le_of_tendsto (hp.sub hc) hbound
#print axioms volume_exact_gap_real_sInf
end Q473Plus.Cad
