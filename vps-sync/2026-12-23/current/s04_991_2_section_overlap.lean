import Mathlib

namespace Q473.CE74.Overlap991
variable {R : Type*} [CommRing R]

private theorem cross (a b : R) (u v : Rˣ) :
    a * ↑u⁻¹ = b * ↑v⁻¹ ↔ a * (v : R) = b * (u : R) := by
  constructor
  · intro h
    calc
      a * (v : R) = (a * ↑u⁻¹) * ↑u * ↑v := by rw [mul_assoc a (↑u⁻¹ : R) ↑u, Units.inv_mul, mul_one]
      _ = (b * ↑v⁻¹) * ↑v * ↑u := by rw [h, mul_right_comm]
      _ = b * ↑u := by rw [mul_assoc b (↑v⁻¹ : R) ↑v, Units.inv_mul, mul_one]
  · intro h
    calc
      a * ↑u⁻¹ = (a * ↑v) * ↑v⁻¹ * ↑u⁻¹ := by rw [mul_assoc a (↑v : R) ↑v⁻¹, Units.mul_inv, mul_one]
      _ = (b * ↑u) * ↑u⁻¹ * ↑v⁻¹ := by rw [h, mul_right_comm]
      _ = b * ↑v⁻¹ := by rw [mul_assoc b (↑u : R) ↑u⁻¹, Units.mul_inv, mul_one]

noncomputable def denom (x r : R) (h : r ∣ x) (n : ℕ) : (Localization.Away x)ˣ :=
  ((show IsUnit (algebraMap R (Localization.Away x) r) from
    IsLocalization.Away.isUnit_of_dvd x h).pow n).unit

theorem overlap (f g a b : R) (m n : ℕ) :
    algebraMap R (Localization.Away (f*g)) a * ↑(denom (f*g) f (dvd_mul_right _ _) m)⁻¹ =
    algebraMap R (Localization.Away (f*g)) b * ↑(denom (f*g) g (dvd_mul_left _ _) n)⁻¹ ↔
    ∃ d : ℕ, (f*g)^d * (a*g^n - b*f^m) = 0 := by
  rw [cross]
  change algebraMap R (Localization.Away (f*g)) a *
      (algebraMap R (Localization.Away (f*g)) g)^n =
      algebraMap R (Localization.Away (f*g)) b *
      (algebraMap R (Localization.Away (f*g)) f)^m ↔ _
  rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub,
    IsLocalization.map_eq_zero_iff (Submonoid.powers (f*g)) (Localization.Away (f*g))]
  constructor
  · rintro ⟨⟨r, d, rfl⟩, h⟩
    exact ⟨d, h⟩
  · rintro ⟨d, h⟩
    exact ⟨⟨_, d, rfl⟩, h⟩

end Q473.CE74.Overlap991
#print axioms Q473.CE74.Overlap991.overlap
