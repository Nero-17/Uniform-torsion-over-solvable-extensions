import Mathlib

namespace Q473.S02ComponentBall

open Filter Topology

theorem component_ball (p : ℕ) [Fact p.Prime] (I : Type*) [Fintype I]
    (r : ℝ) (hr : 0 < r) :
    ∃ c : ℕ, ∀ x : I → ℤ_[p],
      ‖fun i => (p : ℚ_[p])^c * (x i : ℚ_[p])‖ < r := by
  have h : Tendsto (fun c : ℕ => (p : ℚ_[p])^c) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
  obtain ⟨c, hc⟩ := (h.norm.eventually (gt_mem_nhds
    (show ‖(0 : ℚ_[p])‖ < r by simpa using hr))).exists
  refine ⟨c, fun x => lt_of_le_of_lt ?_ hc⟩
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg ((p : ℚ_[p])^c))).2
  intro i
  change ‖(p : ℚ_[p])^c * (x i : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])^c‖
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (x i).property

end Q473.S02ComponentBall
