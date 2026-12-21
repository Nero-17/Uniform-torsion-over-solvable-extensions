import Q473HilbertCoordinateSubstitution
namespace Q473Plus.Effect.Payload
open MvPolynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {d : ℕ}

theorem hilbertListSpanKernel473 (r : R →ₐ[K] MvPolynomial (Fin d) K)
    (eqs : List R) (hzero : ∀ q ∈ eqs, r q = 0) :
    Ideal.span {q | q ∈ eqs} ≤ RingHom.ker r.toRingHom := by
  apply Ideal.span_le.mpr
  intro q hq
  exact RingHom.mem_ker.mpr (hzero q hq)

end Q473Plus.Effect.Payload
