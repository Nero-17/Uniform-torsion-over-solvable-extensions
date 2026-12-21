import Legendre473InversePrincipalCover

noncomputable section
namespace Q473.Legendre473

def inverseRefinedDen (d z : sumPairRing) : sumPairRing :=
  d * (d^2 + (4 - sumPairLeft (x false) - sumPairRight (x false))*z^2)

private theorem refined_mem_generic473 {R : Type*} [CommRing R]
    (P : PrimeSpectrum R) (d z c : R)
    (hz : z ∈ P.asIdeal) (hd : P ∈ PrimeSpectrum.basicOpen d) :
    P ∈ PrimeSpectrum.basicOpen (d * (d^2 + c*z^2)) := by
  change d ∉ P.asIdeal at hd
  change d * (d^2 + c*z^2) ∉ P.asIdeal
  intro h
  have h₂ : d^2 + c*z^2 ∈ P.asIdeal := (P.isPrime.mem_or_mem h).resolve_left hd
  have hz₂ : z^2 ∈ P.asIdeal := by
    rw [sq]
    exact P.asIdeal.mul_mem_left z hz
  have h₃ : c*z^2 ∈ P.asIdeal := P.asIdeal.mul_mem_left c hz₂
  have h₄ : d^2 ∈ P.asIdeal := by
    simpa only [add_sub_cancel_right] using P.asIdeal.sub_mem h₂ h₃
  rw [sq] at h₄
  exact (P.isPrime.mem_or_mem h₄).elim hd hd

theorem inverse_refined_mem (P : PrimeSpectrum sumPairRing) (d z : sumPairRing)
    (hz : z ∈ P.asIdeal) (hd : P ∈ PrimeSpectrum.basicOpen d) :
    P ∈ PrimeSpectrum.basicOpen (inverseRefinedDen d z) := by
  unfold inverseRefinedDen
  exact refined_mem_generic473 (R := sumPairRing) (P := P) d z
    (4 - sumPairLeft (x false) - sumPairRight (x false)) hz hd

theorem inverse_refined_cover (P : PrimeSpectrum sumPairRing) :
    P ∈ PrimeSpectrum.basicOpen inversePairDX ∨ P ∈ PrimeSpectrum.basicOpen sumPairDen ∨
    P ∈ PrimeSpectrum.basicOpen (inverseRefinedDen inversePairDelta inversePairDX) ∨
    P ∈ PrimeSpectrum.basicOpen (inverseRefinedDen inversePairCubic sumPairDen) := by
  by_cases hx : inversePairDX ∈ P.asIdeal
  · right
    by_cases hy : sumPairDen ∈ P.asIdeal
    · right
      rcases finite_pair_principal_cover P with h | h | h | h
      · exact False.elim (h hx)
      · exact False.elim (h hy)
      · exact Or.inl (inverse_refined_mem P _ _ hx h)
      · exact Or.inr (inverse_refined_mem P _ _ hy h)
    · exact Or.inl hy
  · exact Or.inl hx

end Q473.Legendre473
