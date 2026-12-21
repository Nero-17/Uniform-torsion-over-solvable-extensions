import Q473StrataInterfacesN

namespace Q473Plus.Effect.FiniteProof.Strat22
open AlgebraicGeometry Payload Payload.GeometricFamily

/-- The principal cut is tested only on points of the retained source. -/
theorem principalEffectiveLive21 {K R S : Type} [Field K] [CommRing R] [CommRing S]
    {G H : GeometricFamily K} (parent : H.B → G.B)
    (B : S) (chart : G.X → PrimeSpectrum S)
    (baseChart : G.B → PrimeSpectrum R) (r : R)
    (ι : H.X → G.X) (aboveBase : ∀ x : H.X, G.π (ι x) = parent (H.π x))
    (cut : ∀ x ∈ H.total, r ∉ (baseChart (G.π (ι x))).asIdeal)
    (live : ∀ b ∈ baseChart ⁻¹' (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)),
      ∃ y : G.X, G.π y = b ∧ B ∉ (chart y).asIdeal) :
    ∀ b ∈ H.base, Nonempty ↥(Subtype.val ⁻¹' H.total : Set ↥(H.π ⁻¹' {b})) →
      ∃ y : G.X, G.π y = parent b ∧ B ∉ (chart y).asIdeal := by
  refine effectiveImageLive21 (G := G) (H := H) parent B chart _ live ?_
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  rw [← aboveBase x]
  exact cut x hx

#print axioms principalEffectiveLive21
end Q473Plus.Effect.FiniteProof.Strat22

