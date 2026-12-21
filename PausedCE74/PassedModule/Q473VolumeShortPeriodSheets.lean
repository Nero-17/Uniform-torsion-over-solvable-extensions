import Q473VolumeGroupedCycles

open Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

theorem volume_short_period_sheets {P : Type} [Group P]
    {D : ℕ → Type} [∀ n, Fintype (D n)]
    (ρ : P) (σ : ∀ n, Equiv.Perm (D n))
    (vanish : ∀ k : ℕ, ρ ^ k ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    (B : ℕ) :
    Tendsto (fun n =>
      (((Finset.Icc 1 B).filter (fun k => ρ ^ k ≠ 1) |>.biUnion
        (fun k => fixedSheets (σ n) k)).card : ℝ) / Fintype.card (D n))
      atTop (𝓝 0) := by
  let S := (Finset.Icc 1 B).filter (fun k => ρ ^ k ≠ 1)
  have hsum : Tendsto (fun n => ∑ k ∈ S,
      ((fixedSheets (σ n) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum S (fun k hk =>
      vanish k (Finset.mem_filter.mp hk).2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun n => by positivity) ?_
  intro n
  change ((S.biUnion (fun k => fixedSheets (σ n) k)).card : ℝ) / Fintype.card (D n) ≤
    ∑ k ∈ S, ((fixedSheets (σ n) k).card : ℝ) / Fintype.card (D n)
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have bound : (S.biUnion (fun k => fixedSheets (σ n) k)).card ≤
      ∑ k ∈ S, (fixedSheets (σ n) k).card := Finset.card_biUnion_le
  exact_mod_cast bound

end Q473Plus.Cad

