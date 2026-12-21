import Q473StrataEmptyFiberN

namespace Q473Plus.Effect.FiniteProof.Strat22
open AlgebraicGeometry CategoryTheory Topology Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked

/-- The largest base set admitting a smooth witness off the denominator
divisor is open. Only the effective child image needs to lie in it. -/
theorem denominatorMaximalSmoothLex21 {K S : Type} [Field K] [CommRing S]
    {G H : GeometricFamily K} [LocallyOfFinitePresentation G.π]
    (h : Good H) {s : ℕ} (small : s < (size G).1) (parent : H.B → G.B)
    (B : S) (chart : G.X → PrimeSpectrum S) (cont : Continuous chart)
    (ι : H.X → G.X) (emb : IsInducing ι)
    (aboveBase : ∀ y : H.X, G.π (ι y) = parent (H.π y))
    (closed : ∀ y ∈ H.total, B ∈ (chart (ι y)).asIdeal) :
    let V : Set G.B := {b | ∃ y : G.X, y ∈ G.π.smoothLocus ∧
      G.π y = b ∧ B ∉ (chart y).asIdeal}
    IsOpen V ∧ (parent '' (H.π '' H.total) ⊆ V →
      (∀ b ∈ V, IrreducibleSpace ↥(G.π ⁻¹' {b})) →
      (∀ b ∈ V, topologicalKrullDim ↥(G.π ⁻¹' {b}) ≤ s) →
      (size H).1 < (size G).1 ∧ Prod.Lex (· < ·) (· < ·) (size H) (size G)) := by
  intro V
  constructor
  · let U := G.π.smoothLocus
    letI : Smooth (U.ι ≫ G.π) := by
      apply Scheme.Hom.smoothLocus_eq_top_iff.mp
      rw [← Scheme.Hom.preimage_smoothLocus_eq]
      exact top_unique fun x _ => x.property
    let W : Set U := (chart ∘ U.ι) ⁻¹' (PrimeSpectrum.basicOpen B : Set (PrimeSpectrum S))
    have hw : IsOpen W :=
      (PrimeSpectrum.basicOpen B).isOpen.preimage (cont.comp U.ι.continuous)
    have eq : V = (U.ι ≫ G.π) '' W := by
      ext b
      constructor
      · rintro ⟨y, hy, e, hn⟩
        exact ⟨⟨y, hy⟩, hn, e⟩
      · rintro ⟨y, hn, e⟩
        exact ⟨U.ι y, y.property, e, hn⟩
    rw [eq]
    exact (U.ι ≫ G.π).isOpenMap W hw
  · intro inside irr dim
    refine denominatorEffectiveLex21 h small parent V inside irr dim B chart cont ?_ ι emb aboveBase closed
    rintro b ⟨y, _, e, hn⟩
    exact ⟨y, e, hn⟩

#print axioms denominatorMaximalSmoothLex21
end Q473Plus.Effect.FiniteProof.Strat22

