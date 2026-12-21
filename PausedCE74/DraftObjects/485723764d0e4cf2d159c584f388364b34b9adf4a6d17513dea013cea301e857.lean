import Main10Local

namespace Q473Plus.Surface

/-- Conjugation fixes the second coordinate multiplier precisely on the
prescribed layers. This also applies to units of the residue field. -/
theorem simultaneous_fixed_multiplier {G : Type*} [CommGroup G]
    (σ : G ≃* G) (u : G) (inv : σ u = u⁻¹)
    (q : ℕ) (hq : 2 ≤ q) (ord : orderOf u = 2 ^ q - 1) (h a : ℕ) :
    σ (u ^ (2 ^ a : ℕ) / u ^ (2 ^ h : ℕ)) =
      u ^ (2 ^ a : ℕ) / u ^ (2 ^ h : ℕ) ↔ h % q = a % q := by
  rw [← simultaneous_unit_quotient u q hq ord h a]
  let w := u ^ (2 ^ a : ℕ) / u ^ (2 ^ h : ℕ)
  change σ w = w ↔ w = 1
  have conjugate : σ w = w⁻¹ := by
    dsimp [w]
    rw [map_div, map_pow, map_pow, inv, inv_pow, inv_pow]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_comm]
  constructor
  · intro fixed
    have square : w ^ 2 = 1 := by
      calc
        w ^ 2 = w * w := sq w
        _ = w⁻¹ * w := congrArg (fun z => z * w) (fixed.symm.trans conjugate)
        _ = 1 := inv_mul_cancel w
    have torsion : w ^ orderOf u = 1 := by
      dsimp [w]
      rw [div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (2 ^ a) (orderOf u),
        Nat.mul_comm (2 ^ h) (orderOf u), pow_mul, pow_mul, pow_orderOf_eq_one,
        one_pow, one_pow, div_one]
    have even : 2 ^ q = 2 ^ (q - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
    have pos : 0 < (2 : ℕ) ^ (q - 1) := by positivity
    have form : orderOf u = 2 * (2 ^ (q - 1) - 1) + 1 := by omega
    rw [form, pow_succ, pow_mul, square, one_pow, one_mul] at torsion
    exact torsion
  · intro e
    rw [e, map_one]

theorem simultaneous_layer_exponent {G : Type*} [CommGroup G] [DecidableEq G]
    (σ : G ≃* G) (u : G) (inv : σ u = u⁻¹)
    (q : ℕ) (hq : 2 ≤ q) (ord : orderOf u = 2 ^ q - 1)
    (h a L r : ℕ) (large : 6 * L ≤ 4 * r) :
    4 * r * 2 ^ h + L +
      (if σ (u ^ (2 ^ a : ℕ) / u ^ (2 ^ h : ℕ)) =
        u ^ (2 ^ a : ℕ) / u ^ (2 ^ h : ℕ) then 2 * L else L) - 4 * (2 * L) =
      4 * r * 2 ^ h - 6 * L + (if h % q = a % q then L else 0) := by
  have bound : 6 * L ≤ 4 * r * 2 ^ h :=
    large.trans (Nat.le_mul_of_pos_right _ (by positivity))
  simp only [simultaneous_fixed_multiplier σ u inv q hq ord h a]
  split <;> omega

end Q473Plus.Surface
