import Q473HilbertFractionScalarMap
namespace Q473Plus.Effect.Payload
theorem hilbertScalarTowerFromMap473
    {K A E : Type} [Field K] [CommRing A] [Field E]
    [Algebra K A] [Algebra A E] [Algebra K E]
    (φ : A →ₐ[K] E)
    (hφ : ∀ a : A, φ a = algebraMap A E a) :
    IsScalarTower K A E := by
  apply hilbertScalarTower473
  intro k
  exact (φ.commutes k).symm.trans (hφ (algebraMap K A k))

end Q473Plus.Effect.Payload
