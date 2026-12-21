import Q473HilbertQuotientElimination
namespace Q473Plus.Effect.Payload
open MvPolynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {d : ℕ}

theorem hilbertPrimeDenominator473 (I : Ideal R) [I.IsPrime] (g : R) (hg : g ∉ I)
    (q : R) (n : ℕ) : g ^ n * q ∈ I ↔ q ∈ I := by
  constructor
  · intro h
    have hn : g ^ n ∉ I := by
      intro hm
      have hz : Ideal.Quotient.mk I g ≠ 0 := fun h0 => hg (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      exact pow_ne_zero n hz (by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hm)
    exact ((inferInstance : I.IsPrime).mem_or_mem h).resolve_left hn
  · exact fun h => I.mul_mem_left _ h

end Q473Plus.Effect.Payload
