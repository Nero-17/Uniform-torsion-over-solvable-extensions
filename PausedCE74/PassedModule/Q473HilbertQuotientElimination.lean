import Q473HilbertAffineCoordinateRank
namespace Q473Plus.Effect.Payload
open MvPolynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {d : ℕ}

theorem hilbertQuotientElimination473 (I : Ideal R) (f : MvPolynomial (Fin d) K →ₐ[K] R) :
    Function.Injective ((Ideal.Quotient.mkₐ K I).comp f) ↔
      ∀ q, f q ∈ I → q = 0 := by
  constructor
  · intro h q hq
    apply h
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hq
  · intro h x y hxy
    apply sub_eq_zero.mp
    apply h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_sub]
    exact sub_eq_zero.mpr hxy

end Q473Plus.Effect.Payload
