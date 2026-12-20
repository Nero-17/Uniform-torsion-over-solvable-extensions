import TowerSectionLoss
import TowerGrowthBound
open Filter Topology
namespace Q473Plus.Cad

theorem tower_poly_normalized {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (p : Polynomial ℝ) (r : ℕ) (deg : p.natDegree ≤ r) :
    Tendsto (fun k => p.eval (m k : ℝ) / (m k : ℝ)^r) atTop (𝓝 (p.coeff r)) := by
  have ht : Tendsto (fun k => (m k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have lower : Tendsto (fun k => ∑ i ∈ Finset.range r,
      p.coeff i * (m k : ℝ)^i / (m k : ℝ)^r) atTop (𝓝 0) := by
    suffices Tendsto (fun k => ∑ i ∈ Finset.range r,
      p.coeff i * (m k : ℝ)^i / (m k : ℝ)^r) atTop (𝓝 (∑ _i ∈ Finset.range r, (0 : ℝ))) by
      simpa using this
    apply tendsto_finsetSum
    intro i hi
    have hir := Finset.mem_range.mp hi
    have invlim : Tendsto (fun k => ((m k : ℝ)⁻¹)^(r-i)) atTop (𝓝 0) := by
      simpa [zero_pow (show r-i ≠ 0 by omega)] using
        (tendsto_inv_atTop_zero.comp ht).pow (r-i)
    have hl : Tendsto (fun k => p.coeff i * ((m k : ℝ)⁻¹)^(r-i)) atTop (𝓝 0) := by
      simpa using invlim.const_mul (p.coeff i)
    refine hl.congr' ?_
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with k hk
    have hne : (m k : ℝ) ≠ 0 := by positivity
    have he : (m k : ℝ)^r = (m k : ℝ)^i * (m k : ℝ)^(r-i) := by
      rw [← pow_add, Nat.add_sub_of_le hir.le]
    rw [inv_pow, he]
    field_simp
  have final : Tendsto (fun k => (∑ i ∈ Finset.range r,
      p.coeff i * (m k : ℝ)^i / (m k : ℝ)^r) + p.coeff r) atTop (𝓝 (p.coeff r)) := by
    simpa using lower.add_const (p.coeff r)
  refine final.congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0)] with k hk
  have hne : (m k : ℝ) ≠ 0 := by positivity
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le deg), Finset.sum_range_succ,
    add_div, Finset.sum_div]
  field_simp
end Q473Plus.Cad

