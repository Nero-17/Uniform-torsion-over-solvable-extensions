import Q473Plus.Exact.WeightUniformSmall
import Q473Plus.Lie.PowerFixed
namespace Q473Plus.Lie.Grid.Model
open NormedSpace Q473Plus.Exact.Words
open scoped NNReal ENNReal
theorem grid_norm_inputs {p m : ℕ} [Fact p.Prime] {T : Type*} [NormedRing T]
    [NormedAlgebra ℚ_[p] T] (ι : Mat m p →+* T) (hne : ∀ b, ‖ι b‖ ≤ 1) :
    (∀ b : Mat m p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius) ∧
    (∀ b : Mat m p, ‖ι ((p : ℤ_[p])^2 • b)‖ ≤ ((p : ℝ)⁻¹)^2) := by
  have bound (b : Mat m p) : ‖ι ((p : ℤ_[p])^2 • b)‖ ≤ ((p : ℝ)⁻¹)^2 := by
    have scale : ι ((p : ℤ_[p])^2 • b) = (p : ℚ_[p])^2 • ι b := by
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul ℤ_[p], map_nsmul, ← Nat.cast_pow]
      exact (Nat.cast_smul_eq_nsmul ℚ_[p] (p^2) (ι b)).symm
    rw [scale,norm_smul,norm_pow,Padic.norm_p]
    exact mul_le_of_le_one_right (by positivity) (hne b)
  refine ⟨fun b => ?_,bound⟩
  have h : ‖ι ((p : ℤ_[p])^2 • b)‖ < (p : ℝ)⁻¹ := by
    refine lt_of_le_of_lt (bound b) ?_
    rw [pow_two,← Padic.norm_p (p := p)]
    apply mul_lt_of_lt_one_right _ Padic.norm_p_lt_one
    rw [Padic.norm_p]
    have hp := (Fact.out : p.Prime).pos
    positivity
  rw [Metric.mem_eball, edist_dist, dist_zero_right]
  refine lt_of_lt_of_le ?_ (weight_radius p T)
  have hb : ‖ι ((p : ℤ_[p])^2 • b)‖₊ < (p : ℝ≥0)⁻¹ := by
    apply NNReal.coe_lt_coe.mp
    simpa using h
  have hc := ENNReal.coe_lt_coe.mpr hb
  rw [← ENNReal.ofReal_coe_nnreal] at hc
  exact hc

theorem grid_operator_inputs (p m : ℕ) [Fact p.Prime] :
    (∀ b : Mat m p, weightOperator p m ((p : ℤ_[p])^2 • b) ∈ Metric.eball
      (0 : WeightEnd p m) (expSeries ℚ_[p] (WeightEnd p m)).radius) ∧
    (∀ b : Mat m p, ‖weightOperator p m ((p : ℤ_[p])^2 • b)‖ ≤ ((p : ℝ)⁻¹)^2) :=
  grid_norm_inputs (weightOperator p m) (weightOperator_norm p m)
end Q473Plus.Lie.Grid.Model
