import AtlasProperImage
import AtlasDominant

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked

theorem atlasBranchAlternative {R S : Type} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra R S] {D : ℕ}
    (dim : topologicalKrullDim (PrimeSpectrum R) ≤ D) :
    (∃ alg : Algebra (FractionRing R) (FractionRing S),
      (algebraMap S (FractionRing S)).comp (algebraMap R S) =
      (algebraMap (FractionRing R) (FractionRing S)).comp (algebraMap R (FractionRing R))) ∨
    (∃ a : R, a ≠ 0 ∧ algebraMap R S a = 0 ∧
      Set.range (PrimeSpectrum.comap (algebraMap R S)) ⊆ PrimeSpectrum.zeroLocus {a} ∧
      topologicalKrullDim ↥(PrimeSpectrum.zeroLocus ({a} : Set R)) < D) := by
  by_cases h : Function.Injective (algebraMap R S)
  · exact Or.inl (atlasDominant (FractionRing R) (FractionRing S) h)
  · exact Or.inr (atlasProperImage dim h)

#print axioms atlasBranchAlternative
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
