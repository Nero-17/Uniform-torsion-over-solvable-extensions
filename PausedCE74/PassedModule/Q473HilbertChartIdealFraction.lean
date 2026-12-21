import Q473HilbertChartDenominator
import Q473HilbertSaturatedElimination
import Q473HilbertBranchOpenCoordinates
namespace Q473Plus.Effect.Payload
open MvPolynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {d : ℕ}

theorem hilbertChartIdealFraction473 (I : Ideal R) [I.IsPrime] (g : R) (hg : g ∉ I)
    {A E : Type} [CommRing A] [Algebra K A] [Algebra (R ⧸ I) A] [IsScalarTower K (R ⧸ I) A]
    [IsLocalization.Away (Ideal.Quotient.mk I g) A]
    [Field E] [Algebra K E] [Algebra A E] [IsFractionRing A E] [IsScalarTower K A E]
    (f : MvPolynomial (Fin d) K →ₐ[K] R)
    (hs : ∀ q, (∃ n : ℕ, g ^ n * f q ∈ I) → q = 0) :
    ∃ h : MvPolynomial (Fin d) K →ₐ[K] E, Function.Injective h := by
  exact ⟨_, hilbertAwayCoordinates473 (A := A) (E := E) (Ideal.Quotient.mk I g)
    (hilbertBranchDenominator473 I g hg) ((Ideal.Quotient.mkₐ K I).comp f)
    ((hilbertSaturatedElimination473 I g hg f).mpr hs)⟩

end Q473Plus.Effect.Payload
