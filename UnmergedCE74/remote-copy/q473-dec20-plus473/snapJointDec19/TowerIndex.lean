import TowerFixed
import Q473Plus.Cad.StageIndex

open Filter Topology
namespace Q473Plus.Cad

/-- Keep the original indexing, including levels before the chosen base stage.
Only the tail of the tower contributes to the estimate. -/
theorem original_tower_volume {G : Type} [Group G] {ι : Type} [Fintype ι]
    (T : ℕ → Subgroup G) (anti : Antitone T) (b : ℕ)
    (finiteIndex : ∀ j, 0 < (T j).index)
    (mass : ℕ → ι → ℕ) (weight : ι → ℝ) (volume : ℕ → ℝ)
    {c : ℝ} (hc : 0 < c)
    (small : ∀ v, Tendsto (fun j => (mass j v : ℝ) /
      ((T j).comap (T b).subtype).index) atTop (𝓝 0))
    (loss : ∀ᶠ j in atTop,
      (((T j).comap (T b).subtype).index : ℝ) * c -
        (∑ v, weight v * (mass j v : ℝ)) ≤ volume j) :
    0 < c / (2 * ((T b).index : ℝ)) ∧
      ∀ᶠ j in atTop, c / (2 * ((T b).index : ℝ)) * (T j).index ≤ volume j := by
  have identity : ∀ᶠ j in atTop, (T j).index =
      ((T j).comap (T b).subtype).index * (T b).index := by
    filter_upwards [eventually_ge_atTop b] with j hj
    exact (Subgroup.relIndex_mul_index (anti hj)).symm
  have pos : ∀ᶠ j in atTop, 0 < ((T j).comap (T b).subtype).index := by
    filter_upwards [identity] with j hj
    have hp := finiteIndex j
    rw [hj] at hp
    exact Nat.pos_of_ne_zero (fun hz => by
      rw [hz, zero_mul] at hp
      exact (lt_irrefl 0) hp)
  exact Q473Plus.Volume.tower_fixed_proportion
    (degree := fun j => ((T j).comap (T b).subtype).index)
    (index := fun j => (T j).index) (volume := volume)
    mass weight hc (finiteIndex b) pos identity small loss

end Q473Plus.Cad
