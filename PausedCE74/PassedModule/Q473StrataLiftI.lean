import Q473StrataLiftH
import AtlasStrat23FibreOpen

namespace Q473Plus.Effect.FiniteProof.Strat22
open AlgebraicGeometry Topology Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked

/-- Only the retained base, where the denominator survives on each fibre,
is used in this rank comparison. -/
theorem denominatorFibreLex21 {K S : Type} [Field K] [CommRing S]
    {G H : GeometricFamily K} (h : Good H) {s : ℕ}
    (small : s < (size G).1) (parent : H.B → G.B)
    (irr : ∀ b ∈ H.base, IrreducibleSpace ↥(G.π ⁻¹' {parent b}))
    (dim : ∀ b ∈ H.base, topologicalKrullDim ↥(G.π ⁻¹' {parent b}) ≤ s)
    (B : S) (chart : G.X → PrimeSpectrum S) (cont : Continuous chart)
    (live : ∀ b ∈ H.base, ∃ y : G.X, G.π y = parent b ∧ B ∉ (chart y).asIdeal)
    (ι : H.X → G.X) (emb : IsInducing ι)
    (overBase : ∀ y : H.X, G.π (ι y) = parent (H.π y))
    (closed : ∀ y ∈ H.total, B ∈ (chart (ι y)).asIdeal) :
    (size H).1 < (size G).1 ∧ Prod.Lex (· < ·) (· < ·) (size H) (size G) := by
  apply fibreOpenDrop h small parent irr dim
  intro b hb
  let U : Set ↥(G.π ⁻¹' {parent b}) :=
    (chart ∘ Subtype.val) ⁻¹' (PrimeSpectrum.basicOpen B : Set (PrimeSpectrum S))
  obtain ⟨y,hy,ny⟩ := live b hb
  have op : IsOpen U :=
    (PrimeSpectrum.basicOpen B).isOpen.preimage (cont.comp continuous_subtype_val)
  refine ⟨U,op,⟨⟨y,hy⟩,ny⟩,?_⟩
  let f : ↥(Subtype.val ⁻¹' H.total : Set ↥(H.π ⁻¹' {b})) → ↥(G.π ⁻¹' {parent b}) :=
    fun w => ⟨ι w.val.val, (overBase w.val.val).trans (congrArg parent
      (show H.π w.val.val = b from w.val.property))⟩
  refine ⟨f,?_,?_⟩
  · apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
    exact emb.comp (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
  · intro w hw
    exact hw (closed w.val.val w.property)

#print axioms denominatorFibreLex21
end Q473Plus.Effect.FiniteProof.Strat22

