import TowerComponentIndex
open Filter Topology
namespace Q473Plus.Cad

theorem tower_shared_subsequence {a u : ℕ → ℝ} {φ m : ℕ → ℕ}
    {v d : ℝ} (hφ : StrictMono φ) (hm : Tendsto m atTop atTop)
    (ha : Tendsto (a ∘ φ) atTop (𝓝 v)) (hu : Tendsto (u ∘ φ) atTop (𝓝 d))
    {ι : Type} [Fintype ι] (p : ι → Polynomial ℝ) (r : ℕ) (scale : ℝ)
    (deg : ∀ i, (p i).natDegree ≤ r)
    (h : ∀ᶠ k in atTop, u k ≤ a k + ∑ i, scale * ((p i).eval (m k : ℝ) / (m k : ℝ)^r)) :
    d - (∑ i, scale * (p i).coeff r) ≤ v := by
  have lim : Tendsto (fun k => ∑ i, scale * ((p i).eval (m k : ℝ) / (m k : ℝ)^r))
      atTop (𝓝 (∑ i, scale * (p i).coeff r)) := by
    apply tendsto_finsetSum
    intro i _
    exact (tower_poly_normalized hm (p i) r (deg i)).const_mul scale
  apply sub_le_iff_le_add.mpr
  exact le_of_tendsto_of_tendsto hu (ha.add (lim.comp hφ.tendsto_atTop))
    (hφ.tendsto_atTop.eventually h)
end Q473Plus.Cad
