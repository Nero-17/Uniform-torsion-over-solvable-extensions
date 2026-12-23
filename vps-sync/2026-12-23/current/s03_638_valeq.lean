import Mathlib

namespace Q473.ValEq638

open scoped Classical

variable {p : ℕ} [Fact p.Prime]

noncomputable def V (b : ℤ_[p]) : ℕ∞ :=
  if b = 0 then ⊤ else (b.valuation : ℕ∞)

theorem int_val (j : ℤ) :
    (j : ℤ_[p]).valuation = multiplicity p j.natAbs := by
  apply (Nat.cast_injective (R := ℤ))
  rw [← PadicInt.valuation_coe, PadicInt.coe_intCast, Padic.valuation_intCast]
  rfl

private theorem val_le {a b : ℤ_[p]} (hb : b ≠ 0) (h : a ∣ b) :
    a.valuation ≤ b.valuation := by
  obtain ⟨c, rfl⟩ := h
  rw [PadicInt.valuation_mul (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb)]
  exact Nat.le_add_right _ _

theorem val_iff (b : ℤ_[p]) (hb : b ≠ 0) (n : ℕ) :
    b.valuation = n ↔ b ∣ (p : ℤ_[p]) ^ n ∧ (p : ℤ_[p]) ^ n ∣ b := by
  have hp : (p : ℤ_[p]) ^ n ≠ 0 := NeZero.ne _
  constructor
  · intro h
    have he : b = (PadicInt.unitCoeff hb : ℤ_[p]) * (p : ℤ_[p]) ^ n := by
      rw [← h]
      exact PadicInt.unitCoeff_spec hb
    constructor
    · refine ⟨↑((PadicInt.unitCoeff hb)⁻¹), ?_⟩
      conv_rhs => lhs; rw [he]
      rw [mul_comm (↑(PadicInt.unitCoeff hb) : ℤ_[p]), mul_assoc]
      simp
    · exact ⟨↑(PadicInt.unitCoeff hb), he.trans (mul_comm _ _)⟩
  · rintro ⟨h, k⟩
    simpa only [PadicInt.valuation_pow, PadicInt.valuation_p, mul_one] using
      le_antisymm (val_le hp h) (val_le hb k)

theorem valuation_iff (b : ℤ_[p]) (j : ℤ) :
    V b = 1 + V (j : ℤ_[p]) ↔
      (j = 0 → b = 0) ∧ (j ≠ 0 →
        b ∣ (p : ℤ_[p]) ^ (multiplicity p j.natAbs + 1) ∧
        (p : ℤ_[p]) ^ (multiplicity p j.natAbs + 1) ∣ b) := by
  by_cases hj : j = 0
  · subst j
    by_cases hb : b = 0 <;> simp [V, hb]
  have hc : (j : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hj
  have he : 1 + V (j : ℤ_[p]) = ((multiplicity p j.natAbs + 1 : ℕ) : ℕ∞) := by
    rw [V, ite_eq_right hc, int_val, Nat.cast_add, Nat.cast_one, add_comm]
  rw [he]
  by_cases hb : b = 0
  · subst b
    have hpow : (p : ℤ_[p]) ^ (multiplicity p j.natAbs + 1) ≠ 0 := NeZero.ne _
    have hfinite (n : ℕ) : (⊤ : ℕ∞) ≠ (n : ℕ∞) := by simp
    constructor
    · intro e
      exact False.elim (hfinite _ ((show (⊤ : ℕ∞) = V (0 : ℤ_[p]) by simp [V]).trans e))
    · intro h
      exact False.elim (hpow (zero_dvd_iff.mp (h.2 hj).1))
  · rw [V, ite_eq_right hb, ENat.natCast_inj, val_iff b hb]
    simp [hj]

end Q473.ValEq638
