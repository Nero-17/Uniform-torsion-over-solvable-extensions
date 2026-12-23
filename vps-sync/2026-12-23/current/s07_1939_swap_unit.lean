import Mathlib

namespace Q473Plus.S07

theorem swap_unit1939 (g ℓ : ℕ) [Fact ℓ.Prime] (hlt : 2 * g + 1 < ℓ)
    (L : Type*) [Field L] [CharP L ℓ] :
    (∏ m ∈ Finset.Icc 2 (2 * g), ((m : L) ^ 2 - 1)) ≠ 0 ∧
    ∀ (K : Type*) [Field K] [Algebra L K],
      IsUnit (∏ m ∈ Finset.Icc 2 (2 * g), ((m : K) ^ 2 - 1)) := by
  have hcast : ∀ n : ℕ, 0 < n → n < ℓ → (n : L) ≠ 0 := by
    intro n hn hsmall hz
    exact (not_le.mpr hsmall) (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff L ℓ n).mp hz))
  have hprod : (∏ m ∈ Finset.Icc 2 (2 * g), ((m : L) ^ 2 - 1)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro m hm
    obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hm
    have h₁ := hcast (m - 1) (by omega) (by omega)
    have h₂ := hcast (m + 1) (by omega) (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h₁
    rw [Nat.cast_add, Nat.cast_one] at h₂
    rw [show (m : L) ^ 2 - 1 = ((m : L) - 1) * ((m : L) + 1) by ring]
    exact mul_ne_zero h₁ h₂
  refine ⟨hprod, ?_⟩
  intro K _ _
  have h := (isUnit_iff_ne_zero.mpr hprod).map (algebraMap L K)
  simpa only [map_prod, map_sub, map_pow, map_natCast, map_one] using h

end Q473Plus.S07
