import Mathlib

namespace Q473.CE74

-- In a regular chart the normal differential is t times its log generator.
theorem s10_2501_local_pair_b {R : Type*} [CommRing R]
    (t regularCoefficient changeOfFrame : R) (m s : ℕ) (h : s ∣ m) :
    t ^ m ∣ regularCoefficient * (t * changeOfFrame) ^ m ∧
    s * (m / s) = m ∧
    (t ^ s) ^ (m / s) ∣ regularCoefficient * (t * changeOfFrame) ^ m := by
  have order : s * (m / s) = m := Nat.mul_div_cancel' h
  have vanishing : t ^ m ∣ regularCoefficient * (t * changeOfFrame) ^ m := by
    rw [mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  exact ⟨vanishing, order, by rw [← pow_mul, order]; exact vanishing⟩

end Q473.CE74
