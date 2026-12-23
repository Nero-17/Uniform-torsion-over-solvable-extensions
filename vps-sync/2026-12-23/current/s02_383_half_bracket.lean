import Mathlib

namespace Q473.CE74.HalfBracket383

variable {p : ℕ} [hp : Fact p.Prime]

theorem half_valuation : (-1 : ℤ) ≤ ((2 : ℚ_[p])⁻¹).valuation := by
  rw [Padic.valuation_inv, Padic.valuation_ofNat]
  by_cases h : p = 2
  · subst p
    rw [Nat.Prime.multiplicity_self]
    norm_num
  · have hn : ¬ p ∣ 2 := by
      intro hd
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
      have hge := hp.out.two_le
      omega
    rw [multiplicity_eq_zero_of_not_dvd hn]
    norm_num

theorem half_bracket {A : Type*} [Ring A] [Module ℚ_[p] A]
    (F : ℤ → AddSubgroup A) (hF : Antitone F) (d b : ℤ)
    (hbr : ∀ r s : ℤ, ∀ u ∈ F r, ∀ v ∈ F s, u * v - v * u ∈ F (r + s - b))
    (hscale : ∀ c : ℚ_[p], c ≠ 0 → ∀ r : ℤ, ∀ u ∈ F r, c • u ∈ F (r + c.valuation))
    (x y z : A) (hx : x ∈ F (2*d-b)) (hy : y ∈ F (2*d-b))
    (hz : z ∈ F (4*d-6-3*b)) :
    (2 : ℚ_[p])⁻¹ • (x*y-y*x) ∈ F (4*d-3*b-1) ∧
    (2 : ℚ_[p])⁻¹ • (x*y-y*x) + z ∈ F (4*d-6-3*b) := by
  have hv := half_valuation (p := p)
  have hs := hscale (2 : ℚ_[p])⁻¹ (by norm_num) _ _ (hbr (2*d-b) (2*d-b) x hx y hy)
  have hh : (2 : ℚ_[p])⁻¹ • (x*y-y*x) ∈ F (4*d-3*b-1) :=
    hF (show 4*d-3*b-1 ≤ (2*d-b)+(2*d-b)-b+((2 : ℚ_[p])⁻¹).valuation by omega) hs
  exact ⟨hh, (F _).add_mem (hF (show 4*d-6-3*b ≤ 4*d-3*b-1 by omega) hh) hz⟩

end Q473.CE74.HalfBracket383
