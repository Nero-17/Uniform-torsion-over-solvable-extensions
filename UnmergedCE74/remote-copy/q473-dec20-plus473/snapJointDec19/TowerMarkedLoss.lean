import TowerHilbertLoss
open Filter Topology
namespace Q473Plus.Cad
theorem tower_marked_loss {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {ι : Type} [Fintype ι] (p : ι → Polynomial ℝ) (r : ℕ)
    (deg : ∀ i, (p i).natDegree ≤ r)
    (a b e : ℕ → ℝ) (v d c : ℝ) (weight : ι → ℝ) (mass : ι → ℕ)
    (upper : ∀ t : ℝ, v < t → ∀ᶠ k in atTop, a k ≤ t)
    (comparison : ∀ᶠ k in atTop, b k ≤ a k + e k)
    (growth : ∀ t : ℝ, t < d → ∀ N : ℕ, ∃ k ≥ N, t < b k)
    (cost : ∀ᶠ k in atTop, e k ≤ ∑ i, c * ((p i).eval (m k : ℝ) / (m k : ℝ)^r))
    (coefficient : ∀ i, c * (p i).coeff r ≤ weight i * (mass i : ℝ)) :
    d - (∑ i, weight i * (mass i : ℝ)) ≤ v := by
  apply tower_section_loss a b e v d _ upper comparison growth
  intro t ht
  have lim : Tendsto (fun k => ∑ i, c * ((p i).eval (m k : ℝ) / (m k : ℝ)^r))
      atTop (𝓝 (∑ i, c * (p i).coeff r)) := by
    apply tendsto_finsetSum
    intro i _
    exact (tower_poly_normalized hm (p i) r (deg i)).const_mul c
  have bound : (∑ i, c * (p i).coeff r) < t :=
    lt_of_le_of_lt (Finset.sum_le_sum fun i _ => coefficient i) ht
  filter_upwards [cost, lim.eventually (gt_mem_nhds bound)] with k hk hlt
  exact hk.trans (le_of_lt hlt)
end Q473Plus.Cad
