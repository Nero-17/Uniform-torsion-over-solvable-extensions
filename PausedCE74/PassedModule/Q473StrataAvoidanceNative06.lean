import Q473StrataOpenFibre86
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open AlgebraicGeometry TopologicalSpace
theorem componentAvoidanceNative06 {X : Type} [TopologicalSpace X]
    {R : Type} [CommRing R] (p : X → PrimeSpectrum R) (hp : Continuous p)
    {Z : Set X} {z : X} (hz : IsGenericPoint z Z) (b : R) :
    (∃ x ∈ Z, p x ∈ PrimeSpectrum.basicOpen b) ↔ b ∉ (p z).asIdeal := by
  have e : closure ({z} : Set X) = Z := hz
  constructor
  · rintro ⟨x,hx,hb⟩
    rw [← e] at hx
    obtain ⟨y,hy,eq⟩ := mem_closure_iff.mp hx
      (p ⁻¹' (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum R)))
      ((PrimeSpectrum.basicOpen b).isOpen.preimage hp) hb
    have yz : y = z := eq
    subst y
    exact hy
  · intro h
    exact ⟨z, e ▸ (show z ∈ closure ({z} : Set X) from subset_closure rfl), h⟩
end Q473Plus.Effect.FiniteProof.Strat23Support
