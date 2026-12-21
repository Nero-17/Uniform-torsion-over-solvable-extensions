import Q473HilbertFractionScalarRank
namespace Q473Plus.Effect.Payload
theorem hilbertAffineMapFractionRank473 {K A E : Type} [Field K] [CommRing A] [Field E]
    [Algebra K A] [Algebra A E] [Algebra K E] [IsDomain A] [IsFractionRing A E]
    {d : ℕ} (φ : A →ₐ[K] E) (hφ : ∀ a, φ a = algebraMap A E a)
    (f : MvPolynomial (Fin d) K →ₐ[K] A) (hf : Function.Injective f) :
    (d : Cardinal) ≤ Algebra.trdeg K E :=
  hilbertCompatibleCoordinateRank473 (E := E)
    (fun k => (φ.commutes k).symm.trans (hφ (algebraMap K A k))) f hf

end Q473Plus.Effect.Payload
