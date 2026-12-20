import Mathlib

namespace Cartier473

theorem chart_avoids_minimal_prime {R : Type*} [CommRing R]
    (J : Ideal R) (h : R) (hc : {x : R | h * x ∈ J} = (J : Set R))
    (q : Ideal R) (hq : q ∈ J.minimalPrimes) : h ∉ q := by
  intro hh
  obtain ⟨x, hx, hmul⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hq hh
  apply hx
  change x ∈ (J : Set R)
  rw [← hc]
  exact hmul

theorem family_generic_point_basic_open {ι : Type*} {R : ι → Type*}
    [∀ i, CommRing (R i)] (J : ∀ i, Ideal (R i)) (h : ∀ i, R i)
    (hc : ∀ i, {x : R i | h i * x ∈ J i} = (J i : Set (R i)))
    (i : ι) (p : PrimeSpectrum (R i ⧸ J i))
    (hp : p.asIdeal ∈ minimalPrimes (R i ⧸ J i)) :
    p ∈ PrimeSpectrum.basicOpen (Ideal.Quotient.mk (J i) (h i)) := by
  have hm : Ideal.comap (Ideal.Quotient.mk (J i)) p.asIdeal ∈ (J i).minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_comap]
    exact ⟨p.asIdeal, hp, rfl⟩
  exact chart_avoids_minimal_prime (J i) (h i) (hc i) _ hm

end Cartier473
