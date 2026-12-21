import Q473HilbertClearedChartInjection
import Q473HilbertAffineCoordinateRank
namespace Q473Plus.Effect.Payload
variable {K R A : Type} [Field K] [CommRing R] [IsDomain R]
    [CommRing A] [IsDomain A] [Algebra R A] [Algebra K A]
    {g : R} [IsLocalization.Away g A] {d : ℕ}

theorem hilbertNumeratorRank473 (hg : g ≠ 0)
    {F E : Type} [Field F] [Field E] [Algebra A F] [IsFractionRing A F]
    [Algebra K F] [IsScalarTower K A F] [Algebra K E]
    (f : MvPolynomial (Fin d) K →ₐ[K] A)
    (test : ∀ q, ∃ (n : ℕ) (b : R),
      algebraMap R A b = (algebraMap R A g) ^ n * f q ∧ (b = 0 → q = 0))
    (e : F ≃ₐ[K] E) : (d : Cardinal) ≤ Algebra.trdeg K E :=
  hilbertAffineCoordinateRank473 f (hilbertNumeratorInjection473 hg f test) e

end Q473Plus.Effect.Payload
