import Q473StrataLiftI

namespace Q473Plus.Effect.FiniteProof.Strat22
open AlgebraicGeometry Topology Payload Payload.GeometricFamily

variable {K S : Type} [Field K] [CommRing S] {G H : GeometricFamily K}

theorem effectiveImageLive21 (parent : H.B → G.B)
    (B : S) (chart : G.X → PrimeSpectrum S) (V : Set G.B)
    (live : ∀ b ∈ V, ∃ y : G.X, G.π y = b ∧ B ∉ (chart y).asIdeal)
    (inside : parent '' (H.π '' H.total) ⊆ V) :
    ∀ b ∈ H.base, Nonempty ↥(Subtype.val ⁻¹' H.total : Set ↥(H.π ⁻¹' {b})) →
      ∃ y : G.X, G.π y = parent b ∧ B ∉ (chart y).asIdeal := by
  intro b _ h
  obtain ⟨w⟩ := h
  exact live _ (inside ⟨b, ⟨w.val.val, w.property, w.val.property⟩, rfl⟩)

theorem effectiveDenominatorLive21 (parent : H.B → G.B)
    (B : S) (chart : G.X → PrimeSpectrum S)
    (inside : parent '' (H.π '' H.total) ⊆
      G.π '' (chart ⁻¹' (PrimeSpectrum.basicOpen B : Set (PrimeSpectrum S)))) :
    ∀ b ∈ H.base, Nonempty ↥(Subtype.val ⁻¹' H.total : Set ↥(H.π ⁻¹' {b})) →
      ∃ y : G.X, G.π y = parent b ∧ B ∉ (chart y).asIdeal := by
  refine effectiveImageLive21 (G := G) (H := H) parent B chart _ ?_ inside
  rintro b ⟨y,hy,rfl⟩
  exact ⟨y,rfl,hy⟩

#print axioms effectiveImageLive21
#print axioms effectiveDenominatorLive21
end Q473Plus.Effect.FiniteProof.Strat22
