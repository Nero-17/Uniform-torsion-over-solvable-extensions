import Mathlib

namespace Q473Plus.Surface638

variable {E R : Type*} [Field E] [CommRing R]

theorem norm_one_ratio (σ : E ≃+* E) (v : E) (hσ : σ (σ v) = v) :
    σ (σ v / v) = (σ v / v)⁻¹ := by
  rw [map_div₀, hσ, inv_div]

/-- Extend the positive-power calculation in the integral basis to all
integer exponents. The valuation on integers is evaluated on natAbs. -/
theorem all_powers (σ : E ≃+* E) (u : E) (hu : σ u = u⁻¹)
    (a b : E → R) (ha : ∀ x, a (σ x) = a x) (hb : ∀ x, b (σ x) = -b x)
    (a_one : a 1 = 1) (b_one : b 1 = 0)
    (val : R → ℕ∞) (vp : ℕ → ℕ∞)
    (vneg : ∀ x, val (-x) = val x) (vzero : val 0 = ⊤) (pzero : vp 0 = ⊤)
    (positive_power : ∀ n : ℕ, 0 < n →
      IsUnit (a (u ^ n)) ∧ val (b (u ^ n)) = 1 + vp n)
    (j : ℤ) :
    IsUnit (a (u ^ j)) ∧ val (b (u ^ j)) = 1 + vp j.natAbs := by
  cases j with
  | ofNat n =>
    cases n with
    | zero => simp [a_one, b_one, vzero, pzero]
    | succ n =>
      change IsUnit (a (u ^ ((n.succ : ℕ) : ℤ))) ∧
        val (b (u ^ ((n.succ : ℕ) : ℤ))) = 1 + vp n.succ
      rw [zpow_natCast]
      exact positive_power n.succ (Nat.succ_pos n)
  | negSucc n =>
    have he : u ^ (Int.negSucc n) = σ (u ^ (n+1)) := by
      rw [map_pow, hu, inv_pow]
      change u ^ (-((n+1 : ℕ) : ℤ)) = _
      rw [zpow_neg, zpow_natCast]
    rw [he, ha, hb, vneg]
    exact positive_power (n+1) (Nat.succ_pos n)

end Q473Plus.Surface638
