import Mathlib

namespace Q473.CE74.PositiveLift2532
noncomputable section
open Complex

def lift (a : ℂ) (e : ℕ) (t : unitInterval) : ℂ :=
  a * Complex.exp ((t.val : ℂ) * (2 * Real.pi * Complex.I) / (e : ℂ))

set_option maxHeartbeats 400000 in
theorem lift_continuous (a : ℂ) (e : ℕ) : Continuous (lift a e) := by
  have h₀ : Continuous (fun t : unitInterval => (t.val : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_subtype_val
  have h₁ : Continuous (fun t : unitInterval =>
      (t.val : ℂ) * (2 * Real.pi * Complex.I)) :=
    h₀.mul continuous_const
  have h₂ : Continuous (fun t : unitInterval =>
      (t.val : ℂ) * (2 * Real.pi * Complex.I) / (e : ℂ)) :=
    h₁.div_const _
  exact continuous_const.mul (Complex.continuous_exp.comp h₂)

theorem lift_start (a : ℂ) (e : ℕ) : lift a e 0 = a := by simp [lift]

theorem lift_end (a : ℂ) (e : ℕ) :
    lift a e 1 = a * Complex.exp (2 * Real.pi * Complex.I / (e : ℂ)) := by
  simp [lift]

theorem lift_disc {a : ℂ} (ha : a ≠ 0) (hr : ‖a‖ < 1) (e : ℕ) (t : unitInterval) :
    lift a e t ≠ 0 ∧ ‖lift a e t‖ < 1 := by
  refine ⟨mul_ne_zero ha (Complex.exp_ne_zero _), ?_⟩
  have eq : (t.val : ℂ) * (2 * Real.pi * Complex.I) / (e : ℂ) =
      ((t.val * (2 * Real.pi) / (e : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold lift
  rw [norm_mul, eq, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hr

theorem lift_power (a : ℂ) {e : ℕ} (he : 0 < e) (t : unitInterval) :
    lift a e t ^ e = a ^ e * Complex.exp ((t.val : ℂ) * (2 * Real.pi * Complex.I)) := by
  have h : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  unfold lift
  rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ h]

theorem lift_unique {a : ℂ} (ha : a ≠ 0) (hr : ‖a‖ < 1) {e : ℕ} (he : 0 < e)
    (f : unitInterval → ℂ) (hc : Continuous f) (hs : f 0 = a)
    (hp : ∀ t : unitInterval, f t ^ e =
      a ^ e * Complex.exp ((t.val : ℂ) * (2 * Real.pi * Complex.I))) :
    f = lift a e := by
  classical
  have hn (t : unitInterval) := (lift_disc ha hr e t).1
  let roots := Polynomial.nthRootsFinset e (1 : ℂ)
  let ratio : unitInterval → ↥roots := fun t => ⟨f t / lift a e t, by
    apply (Polynomial.mem_nthRootsFinset he (1 : ℂ)).mpr
    rw [div_pow, hp, ← lift_power a he, div_self (pow_ne_zero _ (hn t))]⟩
  have cont : Continuous ratio :=
    (hc.div (lift_continuous a e) hn).subtype_mk _
  haveI : DiscreteTopology ↥roots := by infer_instance
  have single : (Set.range ratio).Subsingleton :=
    (isPreconnected_range cont).subsingleton
  funext t
  have eq := congrArg Subtype.val (single (Set.mem_range_self t) (Set.mem_range_self 0))
  change f t / lift a e t = f 0 / lift a e 0 at eq
  rw [hs, lift_start, div_self ha] at eq
  exact (div_eq_one_iff_eq (hn t)).mp eq

end
end Q473.CE74.PositiveLift2532
