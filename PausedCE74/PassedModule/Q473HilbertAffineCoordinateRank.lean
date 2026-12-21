import Q473HilbertAffinePolynomialTransport
import Q473HilbertBranchPolynomialRank
namespace Q473Plus.Effect.Payload
variable {K E : Type} [Field K] [Field E] [Algebra K E] {d : ℕ}
variable {R F : Type} [CommRing R] [IsDomain R] [Field F] [Algebra K R]
    [Algebra R F] [IsFractionRing R F] [Algebra K F] [IsScalarTower K R F]

theorem hilbertAffineCoordinateRank473 (f : MvPolynomial (Fin d) K →ₐ[K] R)
    (hf : Function.Injective f) (e : F ≃ₐ[K] E) :
    (d : Cardinal) ≤ Algebra.trdeg K E := by
  obtain ⟨h, hh, _⟩ := hilbertAffinePolynomialTransport473 f hf e
  exact hilbertBranchPolynomialRank473 h hh

end Q473Plus.Effect.Payload
