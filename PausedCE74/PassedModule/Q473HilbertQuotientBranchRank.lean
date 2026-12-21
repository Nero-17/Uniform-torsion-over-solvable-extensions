import Q473HilbertQuotientSectionInjection
namespace Q473Plus.Effect.Payload
open MvPolynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {d : ℕ}

theorem hilbertQuotientBranchRank473 (I : Ideal R) [I.IsPrime]
    (f : MvPolynomial (Fin d) K →ₐ[K] R) (r : R →ₐ[K] MvPolynomial (Fin d) K)
    (h : r.comp f = AlgHom.id K _) (hk : I ≤ RingHom.ker r.toRingHom)
    {F E : Type} [Field F] [Field E] [Algebra K F] [Algebra K E]
    [Algebra (R ⧸ I) F] [IsFractionRing (R ⧸ I) F] [IsScalarTower K (R ⧸ I) F]
    (e : F ≃ₐ[K] E) :
    (d : Cardinal) ≤ Algebra.trdeg K E :=
  hilbertAffineCoordinateRank473 ((Ideal.Quotient.mkₐ K I).comp f)
    (hilbertQuotientSectionInjection473 I f r h hk) e

end Q473Plus.Effect.Payload
