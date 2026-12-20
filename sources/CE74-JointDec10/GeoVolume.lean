import TowerPeriod25Volume

namespace Q473Plus.Cad

open Filter

theorem geo_original_volume {G : Type*} [Group G]
    (stage : Subgroup G) [stage.FiniteIndex]
    (tower : ℕ → Subgroup G) (volume : ℕ → ℝ)
    {c : ℝ} (hc : 0 < c)
    (inside : ∀ᶠ j in atTop, tower j ≤ stage)
    (estimate : ∀ᶠ j in atTop,
      c / 2 * ((tower j).relIndex stage : ℝ) ≤ volume j) :
    0 < c / (2 * (stage.index : ℝ)) ∧
      ∀ᶠ j in atTop,
        c / (2 * (stage.index : ℝ)) * ((tower j).index : ℝ) ≤ volume j := by
  refine period25_original_volume hc (show 0 < stage.index from Subgroup.index_pos)
    (fun j => (tower j).index) (fun j => (tower j).relIndex stage)
    volume ?_ estimate
  filter_upwards [inside] with j hj
  exact (Subgroup.relIndex_mul_index hj).symm.trans (Nat.mul_comm _ _)

end Q473Plus.Cad
