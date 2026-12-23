import Mathlib

namespace Q473.S08_2194_Small
open NormedSpace Filter
open scoped NNReal ENNReal

theorem padic_exp_radius (p : ℕ) [Fact p.Prime] (A : Type*) [NormedRing A]
    [NormedAlgebra ℚ_[p] A] : 0 < (expSeries ℚ_[p] A).radius := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).pos
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hz : (p : ℝ) ≠ 0 := by linarith
  let r : ℝ≥0 := (p : ℝ≥0)⁻¹
  have hr : 0 < r := by unfold r; positivity
  refine lt_of_lt_of_le (show (0 : ℝ≥0∞) < ↑r by exact_mod_cast hr)
    ((expSeries ℚ_[p] A).le_radius_of_eventually_le 1 ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : ‖(n.factorial : ℚ_[p])⁻¹‖ ≤ (p : ℝ)^n := by
    rw [norm_inv,Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr n.factorial_ne_zero),
      Padic.valuation_natCast,zpow_neg,zpow_natCast,inv_inv]
    exact pow_le_pow_right₀ hp' (multiplicity_factorial_le p n)
  have b : ‖expSeries ℚ_[p] A n‖ ≤ (p : ℝ)^n := by
    rw [expSeries]
    refine (norm_smul_le ((n.factorial : ℚ_[p])⁻¹) (ContinuousMultilinearMap.mkPiAlgebraFin ℚ_[p] n A)).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousMultilinearMap.norm_mkPiAlgebraFin_le_of_pos hn)).trans h
  refine (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (r : ℝ)^n)).trans ?_
  simp [r,hz]

open scoped Topology
variable {p m : ℕ} [Fact p.Prime]

abbrev Mat (p m : ℕ) [Fact p.Prime] := Matrix (Fin m) (Fin m) ℚ_[p]

section
open scoped Matrix.Norms.Elementwise

theorem small_linear {W : Set (Mat p m)} (hw : W ∈ 𝓝 (0 : Mat p m)) :
    ∀ᶠ a : ℕ in atTop, ∀ X : Mat p m, (∀ i j, ‖X i j‖ ≤ 1) →
      (p : ℚ_[p]) ^ a • X ∈ W := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hw
  have lim : Tendsto (fun a : ℕ => ‖(p : ℚ_[p])‖ ^ a) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one
  filter_upwards [lim.eventually (gt_mem_nhds hε)] with a ha
  intro X hX
  apply hball
  rw [Metric.mem_ball, dist_zero_right]
  have hx : ‖X‖ ≤ 1 := (Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr hX
  refine (norm_smul_le _ _).trans_lt ?_
  rw [norm_pow]
  exact (mul_le_of_le_one_right (by positivity) hx).trans_lt ha

end

private theorem exp_cont_zero (p : ℕ) [Fact p.Prime] (A : Type*) [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [FiniteDimensional ℚ_[p] A] :
    ContinuousAt exp (0 : A) := by
  haveI : CompleteSpace A := FiniteDimensional.completeSpace ℚ_[p] A
  exact (hasFDerivAt_exp_zero_of_radius_pos (padic_exp_radius p A)).continuousAt

open scoped Matrix.Norms.Operator

theorem small_exp {V : Set (Mat p m)} (hv : V ∈ 𝓝 (1 : Mat p m)) :
    ∀ᶠ a : ℕ in atTop, ∀ X : Mat p m, (∀ i j, ‖X i j‖ ≤ 1) →
      exp ((p : ℚ_[p]) ^ a • X) ∈ V := by
  have ct : ContinuousAt exp (0 : Mat p m) :=
    exp_cont_zero p (Mat p m)
  have h : exp ⁻¹' V ∈ 𝓝 (0 : Mat p m) :=
    ct.preimage_mem_nhds (by simpa only [exp_zero] using hv)
  exact small_linear h

end Q473.S08_2194_Small
