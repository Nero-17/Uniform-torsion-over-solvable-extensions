import Mathlib

namespace Q473Plus.Surface

/-- The residue test in the simultaneous construction, including layer zero. -/
theorem simultaneous_power_residue (q : ℕ) (hq : 2 ≤ q) (h a : ℕ) :
    (2 : ZMod (2 ^ q - 1)) ^ h = 2 ^ a ↔ h % q = a % q := by
  have htwo : 4 ≤ (2 : ℕ) ^ q := by
    change (2 : ℕ) ^ 2 ≤ 2 ^ q
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hq
  have period : (2 : ZMod (2 ^ q - 1)) ^ q = 1 := by
    have e : ((2 ^ q - 1 : ℕ) : ZMod (2 ^ q - 1)) = 0 := ZMod.natCast_self _
    rw [Nat.cast_sub (by omega : 1 ≤ (2 : ℕ) ^ q), Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one] at e
    exact sub_eq_zero.mp e
  have reduce (n : ℕ) :
      (2 : ZMod (2 ^ q - 1)) ^ n = 2 ^ (n % q) := by
    calc
      _ = (2 : ZMod (2 ^ q - 1)) ^ (n % q + q * (n / q)) :=
        congrArg (fun k : ℕ => (2 : ZMod (2 ^ q - 1)) ^ k) (Nat.mod_add_div n q).symm
      _ = _ := by rw [pow_add, pow_mul, period, one_pow, mul_one]
  have small (n : ℕ) : (2 : ℕ) ^ (n % q) < 2 ^ q - 1 := by
    have lt := Nat.mod_lt n (by omega : 0 < q)
    have le := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show n % q + 1 ≤ q by omega)
    rw [pow_succ] at le
    omega
  have value (n : ℕ) :
      ((2 : ZMod (2 ^ q - 1)) ^ n).val = 2 ^ (n % q) := by
    rw [reduce n]
    have cast : (2 : ZMod (2 ^ q - 1)) ^ (n % q) =
        ((2 ^ (n % q) : ℕ) : ZMod (2 ^ q - 1)) := by simp
    rw [cast, ZMod.val_natCast, Nat.mod_eq_of_lt (small n)]
  constructor
  · intro e
    have eq := congrArg ZMod.val e
    rw [value h, value a] at eq
    exact (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective eq
  · intro e
    rw [reduce h, reduce a, e]

end Q473Plus.Surface
