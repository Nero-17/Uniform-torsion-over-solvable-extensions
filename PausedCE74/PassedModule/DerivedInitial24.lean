import DerivedDifference24
namespace Q473Plus.Lie.Grid.Model
open Matrix Filter Topology
variable {p d : ℕ} [Fact p.Prime]

theorem integral_error24 (Z : ℕ → Matrix (Fin d) (Fin d) ℤ_[p])
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop) :
    Tendsto (fun m => (p : ℤ_[p]) ^ r m • Z m) atTop (𝓝 0) := by
  have hp : ‖(p : ℤ_[p])‖ < 1 := by
    change ‖((p : ℤ_[p]) : ℚ_[p])‖ < 1
    simpa using (Padic.norm_p_lt_one (p := p))
  have ht : Tendsto (fun m => (p : ℤ_[p]) ^ r m) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).comp hr
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  change Tendsto (fun m => (p : ℤ_[p]) ^ r m * Z m i j) atTop (𝓝 0)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
    (tendsto_zero_iff_norm_tendsto_zero.mp ht)
  change ‖(p : ℤ_[p]) ^ r m * Z m i j‖ ≤ ‖(p : ℤ_[p]) ^ r m‖
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (Z m i j).property)

theorem derived_initial_limits24 (X : Matrix (Fin d) (Fin d) ℤ_[p])
    (Z : ℕ → Matrix (Fin d) (Fin d) ℤ_[p]) (r : ℕ → ℕ)
    (hr : Tendsto r atTop atTop) (u : ℕ → (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (hu : ∀ m, (u m).val - 1 = (p : ℤ_[p]) ^ r m • (X + (p : ℤ_[p]) ^ m • Z m)) :
    Tendsto (fun m => X + (p : ℤ_[p]) ^ m • Z m) atTop (𝓝 X) ∧
    Tendsto (fun m => (u m).val) atTop (𝓝 1) := by
  constructor
  · simpa only [add_zero] using (integral_error24 Z (fun m => m) tendsto_id).const_add X
  · have h := integral_error24 (fun m => X + (p : ℤ_[p]) ^ m • Z m) r hr
    have e : Tendsto (fun m => (u m).val - 1) atTop (𝓝 0) :=
      h.congr' (Eventually.of_forall fun m => (hu m).symm)
    simpa only [sub_add_cancel, zero_add] using e.add_const (1 : Matrix (Fin d) (Fin d) ℤ_[p])

theorem derived_initial_inverse24 (A : ℕ → Matrix (Fin d) (Fin d) ℤ_[p])
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (u : ℕ → (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (hu : ∀ m, (u m).val - 1 = (p : ℤ_[p]) ^ r m • A m) :
    Tendsto (fun m => ((u m)⁻¹).val) atTop (𝓝 1) := by
  have h := integral_error24 (fun m => -(((u m)⁻¹).val * A m)) r hr
  have e : Tendsto (fun m => ((u m)⁻¹).val - 1) atTop (𝓝 0) := by
    refine h.congr' (Eventually.of_forall fun m => ?_)
    change (p : ℤ_[p]) ^ r m • (-(((u m)⁻¹).val * A m)) = ((u m)⁻¹).val - 1
    rw [smul_neg, ← Matrix.mul_smul, ← hu, mul_sub, Units.inv_mul, mul_one, neg_sub]
  simpa only [sub_add_cancel, zero_add] using e.add_const (1 : Matrix (Fin d) (Fin d) ℤ_[p])

end Q473Plus.Lie.Grid.Model

