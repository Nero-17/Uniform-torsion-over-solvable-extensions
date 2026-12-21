import Q473HilbertFractionScalarMap
namespace Q473Plus.Effect.Payload
variable {K A E : Type} [Field K] [CommRing A] [Field E]
    [Algebra K A] [Algebra A E] [Algebra K E]

theorem hilbertCompatibleCoordinateRank473 [IsDomain A] [IsFractionRing A E] {d : ℕ}
    (h : ∀ k : K, algebraMap K E k = algebraMap A E (algebraMap K A k))
    (f : MvPolynomial (Fin d) K →ₐ[K] A) (hf : Function.Injective f) :
    (d : Cardinal) ≤ Algebra.trdeg K E := by
  letI : IsScalarTower K A E := hilbertScalarTower473 h
  exact hilbertBranchPolynomialRank473 ((IsScalarTower.toAlgHom K A E).comp f)
    ((IsFractionRing.injective A E).comp hf)


end Q473Plus.Effect.Payload
