import Q473Plus.Exact.StandardLattice
namespace Q473Plus.Lie.Grid.Model
open Filter Topology
theorem unit_ball_integral {p : ℕ} [Fact p.Prime] {L : Type*} [NormedField L]
    [NormedAlgebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] [IsUltrametricDist L]
    [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L]
    (x : L) (hx : ‖x‖ ≤ 1) : IsIntegral ℤ_[p] x := by
  let S : Subalgebra ℤ_[p] L := {
    carrier := {z | ‖z‖ ≤ 1}
    add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
    mul_mem' := fun {a b} ha hb => by
      change ‖a*b‖ ≤ 1
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ha
    algebraMap_mem' := fun z => by
      change ‖algebraMap ℤ_[p] L z‖ ≤ 1
      rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] L,norm_algebraMap,norm_one,mul_one]
      exact z.property }
  apply IsIntegral.of_mem_of_fg S _ x hx
  obtain ⟨M,fg,near⟩ := Q473Plus.Exact.standardLattice (p := p) (A := L)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp near
  have lim : Tendsto (fun n : ℕ => (p : ℚ_[p])^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
  obtain ⟨n,hn⟩ := (lim.eventually (Metric.ball_mem_nhds _ hr)).exists
  let c := (p : ℚ_[p])^n
  have ne : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hc : ‖c‖ < r := by simpa [Metric.mem_ball,c] using hn
  let f := (c⁻¹ • (LinearMap.id : L →ₗ[ℚ_[p]] L)).restrictScalars ℤ_[p]
  refine (fg.map f).of_le ?_
  intro y hy
  change ‖y‖ ≤ 1 at hy
  refine ⟨c • y,sub ?_,?_⟩
  · rw [Metric.mem_ball,dist_zero_right,norm_smul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hy) hc
  · exact inv_smul_smul₀ ne y
end Q473Plus.Lie.Grid.Model
