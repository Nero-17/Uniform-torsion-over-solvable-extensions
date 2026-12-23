import Mathlib
open Set Filter Topology
namespace Q473Plus.Volume.BigOpen2470

theorem rational_perturbation {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {big : Set E} (hbig : IsOpen big) {D : E} (hD : D ∈ big) (F : E) :
    ∃ ε : ℚ, 0 < ε ∧ D - (ε : ℝ) • F ∈ big := by
  have hc : Continuous (fun t : ℝ => D - t • F) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hn : (fun t : ℝ => D - t • F) ⁻¹' big ∈ 𝓝 (0 : ℝ) :=
    (hbig.preimage hc).mem_nhds (by simpa using hD)
  obtain ⟨δ, hd, sub⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨ε, he, hl⟩ := exists_rat_btwn hd
  refine ⟨ε, by exact_mod_cast he, sub ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos he]
  exact hl

end Q473Plus.Volume.BigOpen2470
