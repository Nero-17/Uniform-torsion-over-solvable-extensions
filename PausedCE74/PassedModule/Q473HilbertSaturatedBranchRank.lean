import Q473HilbertSaturatedElimination
namespace Q473Plus.Effect.Payload
open MvPolynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {d : ℕ}

theorem hilbertSaturatedBranchRank473 (I : Ideal R) [I.IsPrime] (g : R) (hg : g ∉ I)
    (f : MvPolynomial (Fin d) K →ₐ[K] R)
    (hs : ∀ q, (∃ n : ℕ, g ^ n * f q ∈ I) → q = 0)
    {F E : Type} [Field F] [Field E] [Algebra K F] [Algebra K E]
    [Algebra (R ⧸ I) F] [IsFractionRing (R ⧸ I) F] [IsScalarTower K (R ⧸ I) F]
    (e : F ≃ₐ[K] E) : (d : Cardinal) ≤ Algebra.trdeg K E :=
  hilbertAffineCoordinateRank473 ((Ideal.Quotient.mkₐ K I).comp f)
    ((hilbertSaturatedElimination473 I g hg f).mpr hs) e

end Q473Plus.Effect.Payload
