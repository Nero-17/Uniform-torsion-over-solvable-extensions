import Q473HilbertEquationSubstitution
import Q473HilbertQuotientSectionInjection
namespace Q473Plus.Effect.Payload
open MvPolynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {d : ℕ}

theorem hilbertBranchIdealTest473 (I : Ideal R)
    (f : MvPolynomial (Fin d) K →ₐ[K] R) (r : R →ₐ[K] MvPolynomial (Fin d) K)
    (h : r.comp f = AlgHom.id K _) (eqs : List R)
    (hgen : I = Ideal.span {q | q ∈ eqs}) (hz : ∀ q ∈ eqs, r q = 0) :
    Function.Injective ((Ideal.Quotient.mkₐ K I).comp f) := by
  apply hilbertQuotientSectionInjection473 I f r h
  rw [hgen]
  exact hilbertListSpanKernel473 r eqs hz

end Q473Plus.Effect.Payload
