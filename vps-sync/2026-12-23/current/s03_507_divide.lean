import Mathlib

namespace Q473.S03_507_Divide

variable {p n : ℕ} [Fact p.Prime]

def level (t : ℤ) (X : Matrix (Fin n) (Fin n) ℚ_[p]) : Prop :=
  X.trace = 0 ∧ ∀ i j, X i j = 0 ∨
    t ≤ (n : ℤ) * (X i j).valuation + (j.val : ℤ) - (i.val : ℤ)

theorem divide (hn : 3 ≤ n) {t : ℤ} (ht : 30 * (n : ℤ) ≤ t)
    (X : Matrix (Fin n) (Fin n) ℚ_[p]) (hx : level (2 * t) X) :
    ∃ Y, Y = ((p : ℚ_[p]) ^ (12 : ℕ))⁻¹ • X ∧ level t Y ∧
      X = (p : ℚ_[p]) ^ (12 : ℕ) • Y := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc := pow_ne_zero (12 : ℕ) hp
  have hv : (((p : ℚ_[p]) ^ (12 : ℕ))⁻¹).valuation = -12 := by
    rw [← zpow_natCast, ← zpow_neg, Padic.valuation_zpow, Padic.valuation_p]
    norm_num
  refine ⟨_, rfl, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.trace_smul, hx.1, smul_zero]
  · intro i j
    rw [Matrix.smul_apply, smul_eq_mul]
    by_cases h : X i j = 0
    · left; rw [h, mul_zero]
    · right
      rw [Padic.valuation_mul (inv_ne_zero hc) h, hv]
      have hi := (hx.2 i j).resolve_left h
      have hn' : (3 : ℤ) ≤ n := by exact_mod_cast hn
      linarith
  · rw [smul_smul, mul_inv_cancel₀ hc, one_smul]

end Q473.S03_507_Divide
