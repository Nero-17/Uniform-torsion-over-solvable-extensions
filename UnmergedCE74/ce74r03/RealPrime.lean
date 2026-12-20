import FamilyPrime

namespace Cartier473

theorem dense_of_all_minimal_points {S : Type*} [CommRing S]
    (D : Set (PrimeSpectrum S))
    (hd : ∀ p : PrimeSpectrum S, p.asIdeal ∈ minimalPrimes S → p ∈ D) :
    Dense D := by
  intro x
  haveI : x.asIdeal.IsPrime := x.isPrime
  obtain ⟨q, hq, hle⟩ := Ideal.exists_minimalPrimes_le
    (show (⊥ : Ideal S) ≤ x.asIdeal from bot_le)
  let p : PrimeSpectrum S := ⟨q, hq.1.1⟩
  have hs : ({p} : Set (PrimeSpectrum S)) ⊆ D :=
    Set.singleton_subset_iff.mpr (hd p hq)
  apply closure_mono hs
  rw [PrimeSpectrum.closure_singleton]
  exact hle

theorem family_chart_basic_open_dense {ι : Type*} {R : ι → Type*}
    [∀ i, CommRing (R i)] (J : ∀ i, Ideal (R i)) (h : ∀ i, R i)
    (hc : ∀ i, {x : R i | h i * x ∈ J i} = (J i : Set (R i))) (i : ι) :
    Dense (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (J i) (h i)) :
      Set (PrimeSpectrum (R i ⧸ J i))) :=
  dense_of_all_minimal_points _ (family_generic_point_basic_open J h hc i)

end Cartier473
