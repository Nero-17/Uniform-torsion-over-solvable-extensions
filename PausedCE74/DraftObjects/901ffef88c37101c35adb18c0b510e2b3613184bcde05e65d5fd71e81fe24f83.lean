import Mathlib

namespace Cartier473

universe u v

/-- Regularity on a chart survives localization, even if denominators
are zero divisors on other components. -/
theorem chart_regular_localization {R : Type u} [CommRing R]
    (M : Submonoid R) (S : Type v) [CommRing S] [Algebra R S]
    [IsLocalization M S] (h : R) (reg : Function.Injective (h * ·)) :
    Function.Injective (fun x : S => algebraMap R S h * x) := by
  intro x y e
  change algebraMap R S h * x = algebraMap R S h * y at e
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj M (x - y)
  change (x - y) * algebraMap R S (b : R) = algebraMap R S a at hab
  have hz : algebraMap R S (h * a) = algebraMap R S 0 := by
    rw [map_mul, ← hab, ← mul_assoc, mul_sub, e, sub_self, zero_mul, map_zero]
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M S).mp hz
  have ca : (c : R) * a = 0 := by
    apply reg
    simpa only [mul_left_comm (c : R) h a, mul_zero] using hc
  have ha : algebraMap R S a = algebraMap R S 0 :=
    (IsLocalization.eq_iff_exists M S).mpr ⟨c, by rw [ca, mul_zero]⟩
  apply sub_eq_zero.mp
  obtain ⟨w, hw⟩ := (IsLocalization.map_units S b).exists_right_inv
  calc
    x - y = (x - y) * (algebraMap R S (b : R) * w) := by rw [hw, mul_one]
    _ = 0 := by rw [← mul_assoc, hab, ha, map_zero, zero_mul]

/-- Restrict the ambient equation to the quotient chart before testing
regularity. Only then pass to the local ring. -/
theorem quotient_chart_localization {A : Type u} [CommRing A]
    (J : Ideal A) (I : Ideal (A ⧸ J)) (h : A) (n : ℕ)
    (power : I ^ n = Ideal.span {Ideal.Quotient.mk J h})
    (reg : Function.Injective (fun z : A ⧸ J => Ideal.Quotient.mk J h * z))
    (M : Submonoid (A ⧸ J)) (S : Type v) [CommRing S] [Algebra (A ⧸ J) S]
    [IsLocalization M S] :
    (Ideal.map (algebraMap (A ⧸ J) S) I) ^ n =
      Ideal.span {algebraMap (A ⧸ J) S (Ideal.Quotient.mk J h)} ∧
    Function.Injective (fun x : S =>
      algebraMap (A ⧸ J) S (Ideal.Quotient.mk J h) * x) := by
  constructor
  · rw [← Ideal.map_pow, power, Ideal.map_span, Set.image_singleton]
  · exact chart_regular_localization M S _ reg

end Cartier473

