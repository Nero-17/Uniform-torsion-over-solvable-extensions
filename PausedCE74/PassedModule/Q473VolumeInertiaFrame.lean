import Q473VolumeDiscInertia
namespace Q473Plus.Cad

theorem volume_inertia_frame_drop {R : Type*} [CommRing R] [IsDomain R]
    (t : R) (ht : t ≠ 0) (m e j : ℕ) (he : e ∣ m)
    (u : Rˣ) (a : R) :
    (t ^ (m / e)) ^ (e * (j + 1)) ∣
      ((u : R) * t ^ m) ^ j * a ↔
      (t ^ (m / e)) ^ e ∣ a := by
  have h : (t ^ (m / e)) ^ e = t ^ m := by
    rw [← pow_mul, Nat.div_mul_cancel he]
  rw [pow_mul (t ^ (m / e)) e (j + 1), h, pow_succ, mul_pow, mul_comm ((u : R) ^ j),
    mul_assoc]
  constructor
  · rintro ⟨c, hc⟩
    rw [mul_assoc ((t ^ m) ^ j) (t ^ m) c] at hc
    have eq := mul_left_cancel₀ (pow_ne_zero j (pow_ne_zero m ht)) hc
    refine ⟨(↑(u⁻¹) : R) ^ j * c, ?_⟩
    calc
      a = ((↑(u⁻¹) : R) ^ j * (u : R) ^ j) * a := by
        rw [← mul_pow, Units.inv_mul, one_pow, one_mul]
      _ = _ := by rw [mul_assoc, eq]; ring
  · rintro ⟨c, hc⟩
    refine ⟨(u : R) ^ j * c, ?_⟩
    rw [hc]
    ring

end Q473Plus.Cad

