import Mathlib

namespace Q473.CE74.Ratio839
noncomputable section
variable {p : ℕ} [Fact p.Prime] {D : PadicInt p}

abbrev O (D : PadicInt p) := QuadraticAlgebra (PadicInt p) D 0
abbrev Residue (D : PadicInt p) :=
  QuadraticAlgebra (ZMod p) (PadicInt.toZMod D) 0

theorem ratio_unit (r : O D →+* Residue D)
    (hr : ∀ x, (r x).re = PadicInt.toZMod x.re)
    (hi : ∀ x, (r x).im = PadicInt.toZMod x.im)
    (u : (O D)ˣ) (hu : star u.val = (u⁻¹).val)
    (same : orderOf (Units.map r.toMonoidHom u) = orderOf u)
    (odd : Odd (orderOf u)) (a h : ℕ) :
    let z := u ^ (2 ^ a : ℕ) / u ^ (2 ^ h : ℕ)
    z ≠ 1 → IsUnit z.val.im := by
  intro z hz
  by_contra bad
  have zero : PadicInt.toZMod z.val.im = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
    exact bad
  have fixed : r (star z.val) = r z.val := by
    apply QuadraticAlgebra.ext
    · rw [hr, hr, QuadraticAlgebra.re_star, zero_mul, add_zero]
    · rw [hi, hi, QuadraticAlgebra.im_star, map_neg, zero, neg_zero]
  have hu' : star (u⁻¹).val = u.val := by rw [← hu, star_star]
  have conj : star z.val = (z⁻¹).val := by
    dsimp only [z]
    rw [inv_div, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, star_mul, star_pow, hu, hu']
  let R := Units.map r.toMonoidHom
  have inv : (R z)⁻¹ = R z := by
    rw [← map_inv]
    apply Units.ext
    change r (z⁻¹).val = r z.val
    rw [← conj, fixed]
  have sq : R z ^ 2 = 1 := by
    rw [pow_two]
    exact (congrArg (fun y => y * R z) inv.symm).trans (inv_mul_cancel _)
  have kill : R z ^ orderOf u = 1 := by
    rw [← map_pow]
    have zu : z ^ orderOf u = 1 := by
      dsimp only [z]
      rw [div_pow, pow_right_comm u _ (orderOf u), pow_right_comm u _ (orderOf u),
        pow_orderOf_eq_one, one_pow, one_pow, div_one]
    rw [zu, map_one]
  obtain ⟨k, hk⟩ := odd
  rw [hk, pow_add, pow_mul, sq, one_pow, one_mul, pow_one] at kill
  apply hz
  dsimp only [z] at kill ⊢
  rw [map_div, map_pow, map_pow, div_eq_one, pow_inj_mod] at kill
  rw [div_eq_one, pow_inj_mod, ← same]
  exact kill

end
end Q473.CE74.Ratio839
