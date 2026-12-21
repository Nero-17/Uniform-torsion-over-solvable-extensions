import Q473HilbertBranchIdealTest
import Q473HilbertSaturatedElimination
namespace Q473Plus.Effect.Payload
open MvPolynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {d : ℕ}

theorem hilbertSectionSaturation473 (I : Ideal R) [I.IsPrime] (g : R) (hg : g ∉ I)
    (f : MvPolynomial (Fin d) K →ₐ[K] R) (r : R →ₐ[K] MvPolynomial (Fin d) K)
    (h : r.comp f = AlgHom.id K _) (eqs : List R)
    (hgen : I = Ideal.span {q | q ∈ eqs}) (hz : ∀ q ∈ eqs, r q = 0) :
    ∀ q, (∃ n : ℕ, g ^ n * f q ∈ I) → q = 0 :=
  (hilbertSaturatedElimination473 I g hg f).mp (hilbertBranchIdealTest473 I f r h eqs hgen hz)

end Q473Plus.Effect.Payload
