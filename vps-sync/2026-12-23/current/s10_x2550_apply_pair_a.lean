import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

namespace Q473.CE74

theorem algebraicLocalPrimeOfAnalyticDomain
    {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (f : R →+* S) (hf : f.FaithfullyFlat) :
    Ideal.comap f (⊥ : Ideal S) = ⊥ ∧
    (⊥ : Ideal R).IsPrime ∧
    minimalPrimes R = {(⊥ : Ideal R)} := by
  have hzero : Ideal.comap f (⊥ : Ideal S) = ⊥ := by
    ext x
    rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.mem_bot]
    constructor
    · intro h
      exact hf.injective (h.trans (map_zero f).symm)
    · rintro rfl
      exact map_zero f
  have hp : (⊥ : Ideal R).IsPrime := by
    rw [← hzero]
    exact Ideal.comap_isPrime f ⊥
  exact ⟨hzero, hp, Ideal.minimalPrimes_eq_subsingleton_self⟩

end Q473.CE74
