import Q473StrataIntegralChainsNative62
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked

theorem integralGoingUpNative62 {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S]
    (b : PrimeSpectrum S) (a : PrimeSpectrum R)
    (h : PrimeSpectrum.comap (algebraMap R S) b ≤ a) :
    ∃ c, b ≤ c ∧ PrimeSpectrum.comap (algebraMap R S) c = a := by
  obtain ⟨Q,hQ,hp,he⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral a.asIdeal b.asIdeal h
  refine ⟨⟨Q,hp⟩,hQ,?_⟩
  exact PrimeSpectrum.ext he

theorem integralDimOfIncompNative62 {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.IsIntegral) (hinj : Function.Injective f)
    (incomp : ∀ x y : PrimeSpectrum S, x ≤ y →
      PrimeSpectrum.comap f x = PrimeSpectrum.comap f y → x = y) :
    ringKrullDim S = ringKrullDim R := by
  letI : Algebra R S := f.toAlgebra
  letI : Algebra.IsIntegral R S := ⟨fun x => hf x⟩
  exact integralChainsNative62 f (hf.comap_surjective hinj)
    (integralGoingUpNative62 (R := R) (S := S)) incomp

#print axioms integralDimOfIncompNative62
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
