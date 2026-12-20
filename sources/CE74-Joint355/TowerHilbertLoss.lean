import TowerPolyNormalized
open Filter Topology
namespace Q473Plus.Cad

theorem tower_hilbert_loss {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (p : Polynomial ℝ) (r : ℕ) (deg : p.natDegree ≤ r)
    (a b e : ℕ → ℝ) (v d w c : ℝ)
    (upper : ∀ t : ℝ, v < t → ∀ᶠ k in atTop, a k ≤ t)
    (comparison : ∀ᶠ k in atTop, b k ≤ a k + e k)
    (growth : ∀ t : ℝ, t < d → ∀ N : ℕ, ∃ k ≥ N, t < b k)
    (cost : ∀ᶠ k in atTop, e k ≤ c * (p.eval (m k : ℝ) / (m k : ℝ)^r))
    (coefficient : c * p.coeff r ≤ w) : d - w ≤ v := by
  apply tower_section_loss a b e v d w upper comparison growth
  intro t ht
  have lim := (tower_poly_normalized hm p r deg).const_mul c
  filter_upwards [cost, lim.eventually (gt_mem_nhds (coefficient.trans_lt ht))] with k hk hlt
  exact hk.trans (le_of_lt hlt)
end Q473Plus.Cad
