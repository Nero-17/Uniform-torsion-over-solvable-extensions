import Mathlib
open Module Filter
namespace Q473Plus.Cad
theorem volume_marked_ideal_pow {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (e : R) (b : S) (u : Sˣ) (hb : b = (u : S) * φ e) (m : ℕ) :
    Ideal.span ({b ^ m} : Set S) = Ideal.span ({φ (e ^ m)} : Set S) := by
  rw [hb, mul_pow, map_pow]
  ext z
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · intro h
    exact dvd_trans (dvd_mul_left _ _) h
  · rintro ⟨c, hc⟩
    refine ⟨(↑(u⁻¹) : S) ^ m * c, ?_⟩
    calc
      z = φ e ^ m * c := hc
      _ = ((u : S) ^ m * (↑(u⁻¹) : S) ^ m) * (φ e ^ m * c) := by
        rw [← mul_pow, Units.mul_inv, one_pow, one_mul]
      _ = _ := by ring

theorem volume_marked_full_thickness {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : R) (z : S) (u : Sˣ) (e m : ℕ)
    (ram : φ x = (u : S) * z ^ e) :
    Ideal.span ({φ (x ^ m)} : Set S) = Ideal.span ({z ^ (e*m)} : Set S) := by
  rw [pow_mul]
  have h := volume_marked_ideal_pow (RingHom.id S) (z^e) (φ x) u ram m
  rw [map_pow]
  exact h
end Q473Plus.Cad
