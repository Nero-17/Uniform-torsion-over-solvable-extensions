import Q473HilbertSectionSaturation
import Q473HilbertChartIdealFraction
import Q473HilbertChartDenominator
import Q473HilbertSaturatedElimination
import Q473HilbertBranchOpenCoordinates
namespace Q473Plus.Effect.Payload
open MvPolynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {d : ℕ}

theorem hilbertSectionFraction473 (I : Ideal R) [I.IsPrime] (g : R) (hg : g ∉ I)
    {A E : Type} [CommRing A] [Algebra K A] [Algebra (R ⧸ I) A] [IsScalarTower K (R ⧸ I) A]
    [IsLocalization.Away (Ideal.Quotient.mk I g) A]
    [Field E] [Algebra K E] [Algebra A E] [IsFractionRing A E] [IsScalarTower K A E]
    (f : MvPolynomial (Fin d) K →ₐ[K] R) (r : R →ₐ[K] MvPolynomial (Fin d) K)
    (h : r.comp f = AlgHom.id K _) (eqs : List R)
    (hgen : I = Ideal.span {q | q ∈ eqs}) (hz : ∀ q ∈ eqs, r q = 0) :
    ∃ h : MvPolynomial (Fin d) K →ₐ[K] E, Function.Injective h :=
  hilbertChartIdealFraction473 (A := A) I g hg f
    (hilbertSectionSaturation473 I g hg f r h eqs hgen hz)

end Q473Plus.Effect.Payload
