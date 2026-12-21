import Mathlib

namespace Q473Plus.Volume

theorem kummer_support_eq {R : Type*} [CommRing R] (u t : R) (hu : IsUnit u)
    (e : ℕ) (he : 0 < e) :
    {P : PrimeSpectrum R | u * t ^ e ∈ P.asIdeal} = {P | t ∈ P.asIdeal} := by
  ext P
  change u * t ^ e ∈ P.asIdeal ↔ t ∈ P.asIdeal
  have hp : P.asIdeal.IsPrime := P.isPrime
  constructor
  · intro h
    exact hp.mem_of_pow_mem e ((hp.mem_or_mem h).resolve_left (fun hU =>
      hp.ne_top (P.asIdeal.eq_top_of_isUnit_mem hU hu)))
  · intro h
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [pow_succ]
    exact P.asIdeal.mul_mem_left _ (P.asIdeal.mul_mem_left _ h)

theorem boundary_unit_image {R D : Type*} [CommRing R] [TopologicalSpace D]
    (u t : R) (hu : IsUnit u) (e : ℕ) (he : 0 < e)
    (j : PrimeSpectrum R → D)
    (hi : IsIrreducible {P : PrimeSpectrum R | t ∈ P.asIdeal})
    (hc : ContinuousOn j {P : PrimeSpectrum R | t ∈ P.asIdeal})
    (ho : IsOpen (j '' {P : PrimeSpectrum R | t ∈ P.asIdeal})) :
    IsOpen (j '' {P : PrimeSpectrum R | u * t ^ e ∈ P.asIdeal}) ∧
      IsIrreducible (j '' {P : PrimeSpectrum R | u * t ^ e ∈ P.asIdeal}) := by
  rw [kummer_support_eq u t hu e he]
  exact ⟨ho, hi.image j hc⟩

end Q473Plus.Volume
