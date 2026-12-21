import Mathlib

namespace Cartier473

theorem colon_open77 {R S : Type*} [CommRing R] [CommRing S]
    (q : R →+* S) (J : Ideal S) (h f a : R) (n d : ℕ)
    (hf : IsUnit (q f)) (u : Sˣ) (g z : S)
    (hg : q f ^ d * g = (u : S) * q h)
    (hz : q f ^ n * z = q a) :
    g * z ∈ J ↔ h * a ∈ Ideal.comap q J := by
  have unit_mem : ∀ w t : S, IsUnit w → (w * t ∈ J ↔ t ∈ J) := by
    rintro _ t ⟨v, rfl⟩
    constructor
    · intro ht
      have he := J.mul_mem_left (↑(v⁻¹) : S) ht
      simpa only [← mul_assoc, Units.inv_mul, one_mul] using he
    · exact J.mul_mem_left _
  change g * z ∈ J ↔ q (h * a) ∈ J
  rw [← unit_mem _ (g * z) (hf.pow (d + n)), pow_add,
    mul_mul_mul_comm (q f ^ d) (q f ^ n) g z, hg, hz, mul_assoc,
    unit_mem _ _ u.isUnit, map_mul]

theorem colon_restrict77 {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (q : R →+* S) (res : S →+* T) (J : Ideal T) (h f a : R) (n d : ℕ)
    (hf : IsUnit (q f)) (u : Sˣ) (g z : S)
    (hg : q f ^ d * g = (u : S) * q h)
    (hz : q f ^ n * z = q a) :
    res g * res z ∈ J ↔ h * a ∈ Ideal.comap (res.comp q) J := by
  rw [← map_mul]
  exact colon_open77 q (Ideal.comap res J) h f a n d hf u g z hg hz

end Cartier473
