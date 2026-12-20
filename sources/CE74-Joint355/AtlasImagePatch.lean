import Q473Plus.Effect.GenericDominance

namespace Q473Plus.Effect.Atlas
open Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

theorem imagePatch {K A B : Type} [Field K] [CommRing A] [IsDomain A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (f : A →ₐ[K] B) (hf : Function.Injective f) :
    ∃ w : A, w ≠ 0 ∧ ∀ p : PrimeSpectrum A, w ∉ p.asIdeal →
      p ∈ Set.range (PrimeSpectrum.comap f.toRingHom) := by
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have fp : f.toRingHom.FinitePresentation := by
    apply RingHom.FinitePresentation.of_finiteType.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K A)
    rw [show f.toRingHom.comp (algebraMap K A) = algebraMap K B from RingHom.ext f.commutes]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨w, hw, hs⟩ := generic_basic (PrimeSpectrum.isConstructible_range_comap fp)
    ((generic_image_iff f.toRingHom).mpr hf)
  exact ⟨w, hw, fun p hp => hs (show p ∈ PrimeSpectrum.basicOpen w from hp)⟩

#print axioms imagePatch
end Q473Plus.Effect.Atlas
