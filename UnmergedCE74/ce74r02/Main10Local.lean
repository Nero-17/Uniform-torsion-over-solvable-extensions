import Main10

namespace Q473Plus.Surface

private theorem power_test_ordered {G : Type*} [Group G] (u : G)
    (x y : ℕ) (le : y ≤ x) :
    u ^ x = u ^ y ↔ (x : ZMod (orderOf u)) = (y : ZMod (orderOf u)) := by
  have e : u ^ x = u ^ (x - y) * u ^ y := by
    rw [← pow_add, Nat.sub_add_cancel le]
  calc
    u ^ x = u ^ y ↔ u ^ (x - y) = 1 := by
      rw [e]
      exact ⟨fun eq => mul_right_cancel (eq.trans (one_mul _).symm),
        fun eq => by rw [eq, one_mul]⟩
    _ ↔ orderOf u ∣ x - y := orderOf_dvd_iff_pow_eq_one.symm
    _ ↔ ((x - y : ℕ) : ZMod (orderOf u)) = 0 := (ZMod.natCast_eq_zero_iff _ _).symm
    _ ↔ _ := by rw [Nat.cast_sub le, sub_eq_zero]

/-- Test the actual quotient of the two powers, without subtracting natural
exponents in the wrong order at the initial layers. -/
theorem simultaneous_unit_quotient {G : Type*} [Group G] (u : G)
    (q : ℕ) (hq : 2 ≤ q) (ord : orderOf u = 2 ^ q - 1) (h a : ℕ) :
    u ^ (2 ^ a : ℕ) / u ^ (2 ^ h : ℕ) = 1 ↔ h % q = a % q := by
  have quotient (x y : G) : x / y = 1 ↔ y = x := by
    constructor
    · intro e
      have t := congrArg (fun z : G => z * y) e
      simp only [div_eq_mul_inv, mul_assoc, inv_mul_cancel, mul_one, one_mul] at t
      exact t.symm
    · intro e
      rw [e, div_eq_mul_inv, mul_inv_cancel]
  rw [quotient]
  have test : ∀ x y : ℕ, u ^ x = u ^ y ↔
      (x : ZMod (orderOf u)) = (y : ZMod (orderOf u)) := by
    intro x y
    rcases le_total y x with le | le
    · exact power_test_ordered u x y le
    · exact eq_comm.trans ((power_test_ordered u y x le).trans eq_comm)
  rw [test, ord, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  exact simultaneous_power_residue q hq h a

end Q473Plus.Surface

