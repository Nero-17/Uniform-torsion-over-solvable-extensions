import Q473Plus.Effect.ComplexAffine

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked

variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
  [Algebra R S]

theorem atlasDominant (K L : Type) [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L]
    (hinj : Function.Injective (algebraMap R S)) :
    ∃ alg : Algebra K L,
      (algebraMap S L).comp (algebraMap R S) =
      (algebraMap K L).comp (algebraMap R K) := by
  let f := (algebraMap S L).comp (algebraMap R S)
  have hf : Function.Injective f := (IsFractionRing.injective S L).comp hinj
  let g : K →+* L := IsFractionRing.lift (g := f) hf
  refine ⟨g.toAlgebra, ?_⟩
  apply RingHom.ext
  intro x
  change f x = g (algebraMap R K x)
  exact (IsFractionRing.lift_algebraMap (g := f) hf x).symm

#print axioms atlasDominant
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

