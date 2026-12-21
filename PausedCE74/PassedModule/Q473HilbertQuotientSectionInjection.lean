import Q473HilbertQuotientElimination
namespace Q473Plus.Effect.Payload
open MvPolynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {d : ℕ}

theorem hilbertQuotientSectionInjection473 (I : Ideal R)
    (f : MvPolynomial (Fin d) K →ₐ[K] R) (r : R →ₐ[K] MvPolynomial (Fin d) K)
    (h : r.comp f = AlgHom.id K _) (hk : I ≤ RingHom.ker r.toRingHom) :
    Function.Injective ((Ideal.Quotient.mkₐ K I).comp f) := by
  apply (hilbertQuotientElimination473 I f).mpr
  intro q hq
  have he : r (f q) = q := DFunLike.congr_fun h q
  exact he.symm.trans (RingHom.mem_ker.mp (hk hq))

end Q473Plus.Effect.Payload
