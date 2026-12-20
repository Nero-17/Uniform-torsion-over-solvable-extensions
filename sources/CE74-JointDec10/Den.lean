import Mathlib

namespace Q473.LogDenominator
open Filter

theorem estimate {p r j : ℕ} (hp : p.Prime) (hr : 0 < r) (hj : 0 < j) :
    (j / r : ℕ) - (r : ℤ) ≤ 2 * ((j / r : ℕ) : ℤ) - (padicValNat p j : ℤ) := by
  have growth (n : ℕ) : n < p ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have := Nat.mul_le_mul_left (p ^ n) hp.two_le
      omega
  have h : p ^ padicValNat p j < p ^ (r + j / r) := by
    calc
      _ ≤ j := Nat.le_of_dvd hj (by
        rw [Nat.padicValNat_def]
        exact pow_multiplicity_dvd p j)
      _ < r * (j / r + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        have := Nat.mod_add_div j r
        have := Nat.mod_lt j hr
        omega
      _ ≤ p ^ (r + j / r) := by
        rw [pow_add]
        exact Nat.mul_le_mul (growth r).le (growth (j / r))
  have hlt : padicValNat p j < r + j / r := by
    by_contra! hn
    exact h.not_ge (Nat.pow_le_pow_right hp.pos hn)
  omega

theorem bounds {p r N : ℕ} (hp : p.Prime) (hr : 0 < r) (hN : r ≤ N) :
    (∀ j : ℕ, 0 < j → -(2 * (N : ℤ)) ≤
      2 * ((j / r : ℕ) : ℤ) - (padicValNat p j : ℤ)) ∧
    Tendsto (fun j : ℕ => 2 * ((j / r : ℕ) : ℤ) - (padicValNat p j : ℤ)) atTop atTop := by
  constructor
  · intro j hj
    have := estimate hp hr hj
    omega
  · refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop ((b.toNat + r) * r + 1)] with j hj
    have hq : b.toNat + r ≤ j / r := (Nat.le_div_iff_mul_le hr).2 (by omega)
    have := estimate hp hr (show 0 < j by omega)
    omega

end Q473.LogDenominator
