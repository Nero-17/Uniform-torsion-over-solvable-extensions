import Mathlib

open PrimeSpectrum
namespace Q473.CE74.KummerSupport

theorem reduced_preimage {A B : Type*} [CommRing A] [CommRing B]
    (q : A →+* B) (surj : Function.Surjective (PrimeSpectrum.comap q))
    (t : A) (x : B) (n : ℕ) (hn : 0 < n) (power : q t = x ^ n)
    (domain : IsDomain (B ⧸ Ideal.span ({x} : Set B))) :
    zeroLocus ((Ideal.span ({t} : Set A)).radical : Set A) =
      PrimeSpectrum.comap q '' zeroLocus ({x} : Set B) ∧
    IsIrreducible (zeroLocus ((Ideal.span ({t} : Set A)).radical : Set A)) := by
  rw [zeroLocus_radical, zeroLocus_span]
  have prime : (Ideal.span ({x} : Set B)).IsPrime := by
    rw [← Ideal.Quotient.isDomain_iff_prime]
    exact domain
  have irr : IsIrreducible (zeroLocus ({x} : Set B)) := by
    rw [← zeroLocus_span]
    exact (isIrreducible_zeroLocus_iff_of_radical _ prime.isRadical).mpr prime
  have point (P : PrimeSpectrum B) :
      PrimeSpectrum.comap q P ∈ zeroLocus ({t} : Set A) ↔
        P ∈ zeroLocus ({x} : Set B) := by
    change ({t} : Set A) ⊆ (PrimeSpectrum.comap q P).asIdeal ↔
      ({x} : Set B) ⊆ P.asIdeal
    rw [Set.singleton_subset_iff, Set.singleton_subset_iff]
    change q t ∈ P.asIdeal ↔ x ∈ P.asIdeal
    rw [power]
    exact ⟨fun h => P.isPrime.mem_of_pow_mem n h,
      fun h => P.asIdeal.pow_mem_of_mem h n hn⟩
  have eq : zeroLocus ({t} : Set A) = PrimeSpectrum.comap q '' zeroLocus ({x} : Set B) := by
    ext p
    constructor
    · obtain ⟨P, rfl⟩ := surj p
      exact fun h => ⟨P, (point P).mp h, rfl⟩
    · rintro ⟨P, h, rfl⟩
      exact (point P).mpr h
  refine ⟨eq, ?_⟩
  rw [eq]
  exact irr.image _ (continuous_comap q).continuousOn

end Q473.CE74.KummerSupport
