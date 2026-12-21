import Mathlib

namespace Cartier473
theorem colon_layers46 {R : Type*} [CommRing R] (J : Ideal R) (a z : R)
    (sat : ∀ t : R, a * t ∈ J → t ∈ J) (n r : ℕ) :
    Ideal.Quotient.mk J a ^ (n + r) ∣ Ideal.Quotient.mk J (a ^ r * z) ↔
      Ideal.Quotient.mk J a ^ n ∣ Ideal.Quotient.mk J z := by
  have reg : Function.Injective
      (fun t : R ⧸ J => Ideal.Quotient.mk J a * t) := by
    intro x y h
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x - y)
    apply sub_eq_zero.mp
    rw [← hb]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply sat
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul, hb, mul_sub, sub_eq_zero]
    exact h
  have inj : Function.Injective (fun t : R ⧸ J => Ideal.Quotient.mk J a ^ r * t) := by
    induction r with
    | zero =>
      intro x y h
      simpa using h
    | succ r ih =>
      intro x y h
      apply ih
      apply reg
      simpa only [pow_succ', mul_assoc] using h
  rw [map_mul, map_pow, Nat.add_comm n r, pow_add]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, inj ?_⟩
    simpa only [mul_assoc] using hb
  · rintro ⟨b, hb⟩
    exact ⟨b, by rw [hb, mul_assoc]⟩

end Cartier473
