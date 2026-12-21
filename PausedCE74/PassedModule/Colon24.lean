import Mathlib
namespace Cartier473

theorem clear_kernel24 {R A : Type*} [CommRing R] [CommRing A]
    (J : Ideal R) (x : R) [Algebra (R ⧸ J) A]
    [IsLocalization.Away (Ideal.Quotient.mk J x) A]
    (a : R) (ha : algebraMap (R ⧸ J) A (Ideal.Quotient.mk J a) = 0) :
    ∃ m : ℕ, x ^ m * a ∈ J := by
  have hz : algebraMap (R ⧸ J) A (Ideal.Quotient.mk J a) =
      algebraMap (R ⧸ J) A 0 := ha.trans (map_zero _).symm
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists
    (Submonoid.powers (Ideal.Quotient.mk J x)) A).mp hz
  obtain ⟨m, hm⟩ := c.property
  refine ⟨m, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change Ideal.Quotient.mk J x ^ m = (c : R ⧸ J) at hm
  rw [map_mul, map_pow, hm]
  exact hc.trans (mul_zero _)

end Cartier473

