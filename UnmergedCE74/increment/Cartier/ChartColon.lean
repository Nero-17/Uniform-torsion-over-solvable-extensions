import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace Cartier473

/-- The colon ideal (J : h), written by its membership condition.
No reducedness or irreducibility assumption is required. -/
theorem chart_colon_eq_iff_injective {R : Type*} [CommRing R]
    (J : Ideal R) (h : R) :
    {x : R | h * x ∈ J} = (J : Set R) ↔
      Function.Injective (fun t : R ⧸ J => Ideal.Quotient.mk J h * t) := by
  constructor
  · intro hc a b hab
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (a - b)
    have hm : h * x ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_mul, hx, mul_sub, sub_eq_zero]
      exact hab
    have hxJ : x ∈ J := by
      change x ∈ (J : Set R)
      rw [← hc]
      exact hm
    apply sub_eq_zero.mp
    rw [← hx]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hxJ
  · intro hinj
    ext x
    change h * x ∈ J ↔ x ∈ J
    constructor
    · intro hm
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply hinj
      change Ideal.Quotient.mk J h * Ideal.Quotient.mk J x =
        Ideal.Quotient.mk J h * 0
      rw [mul_zero, ← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hm
    · exact fun hx => J.mul_mem_left h hx

end Cartier473
