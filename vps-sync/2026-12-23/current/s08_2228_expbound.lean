import Mathlib

namespace Q473.ExpBound2228
open scoped Matrix.Norms.Elementwise

variable {p : ℕ} [hp : Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
local notation "M" => Matrix ι ι ℚ_[p]

theorem factorial_bound (i : ℕ) : ‖(i.factorial : ℚ_[p])⁻¹‖ ≤ (p : ℝ)^i := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.pos
  have hv : multiplicity p i.factorial ≤ i := multiplicity_factorial_le p i
  rw [norm_inv, Padic.norm_eq_zpow_neg_valuation
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)),
    Padic.valuation_natCast, zpow_neg, zpow_natCast, inv_inv]
  exact pow_le_pow_right₀ hp1 hv

theorem exp_bound (X : M)
    (hmul : ∀ A B : M, ‖A * B‖ ≤ ‖A‖ * ‖B‖)
    (hone : ‖(1 : M)‖ = 1)
    (hx : ‖X‖ ≤ ((p : ℝ)⁻¹)^2) :
    (∀ i : ℕ, ‖(i.factorial : ℚ_[p])⁻¹ • X^i‖ ≤ ((p : ℝ)⁻¹)^i) ∧
    Summable (fun i : ℕ => (i.factorial : ℚ_[p])⁻¹ • X^i) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have powers (i : ℕ) : ‖X^i‖ ≤ (((p : ℝ)⁻¹)^2)^i := by
    induction i with
    | zero => simp [hone]
    | succ i ih =>
      rw [pow_succ, pow_succ (((p : ℝ)⁻¹)^2)]
      exact (hmul _ _).trans (mul_le_mul ih hx (norm_nonneg _) (by positivity))
  have bound (i : ℕ) : ‖(i.factorial : ℚ_[p])⁻¹ • X^i‖ ≤ ((p : ℝ)⁻¹)^i := by
    rw [norm_smul]
    calc
      _ ≤ (p : ℝ)^i * (((p : ℝ)⁻¹)^2)^i :=
        mul_le_mul (factorial_bound i) (powers i) (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [← mul_pow, sq, ← mul_assoc, mul_inv_cancel₀ hp0.ne', one_mul]
  refine ⟨bound, ?_⟩
  let term : ℕ → M := fun i => (i.factorial : ℚ_[p])⁻¹ • X^i
  change Summable (fun i : ℕ => fun a b : ι => term i a b)
  refine Pi.summable.mpr fun a => Pi.summable.mpr fun b => ?_
  apply Summable.of_norm_bounded
    (summable_geometric_of_lt_one (inv_nonneg.mpr hp0.le) (inv_lt_one_of_one_lt₀ hp1))
  intro i
  exact (Matrix.norm_apply_le_norm (term i) (i := a) (j := b)).trans (bound i)

end Q473.ExpBound2228
