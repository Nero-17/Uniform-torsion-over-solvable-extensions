import Q473StrataLiftK
import AtlasStrat23FibreOpen

namespace Q473Plus.Effect.FiniteProof.Strat22
open AlgebraicGeometry Topology Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked

theorem denominatorEffectiveLex21 {K S : Type} [Field K] [CommRing S]
    {G H : GeometricFamily K} (h : Good H) {s : ℕ}
    (small : s < (size G).1) (parent : H.B → G.B) (V : Set G.B)
    (inside : parent '' (H.π '' H.total) ⊆ V)
    (irr : ∀ b ∈ V, IrreducibleSpace ↥(G.π ⁻¹' {b}))
    (dim : ∀ b ∈ V, topologicalKrullDim ↥(G.π ⁻¹' {b}) ≤ s)
    (B : S) (chart : G.X → PrimeSpectrum S) (cont : Continuous chart)
    (live : ∀ b ∈ V, ∃ y : G.X, G.π y = b ∧ B ∉ (chart y).asIdeal)
    (ι : H.X → G.X) (emb : IsInducing ι)
    (aboveBase : ∀ y : H.X, G.π (ι y) = parent (H.π y))
    (closed : ∀ y ∈ H.total, B ∈ (chart (ι y)).asIdeal) :
    (size H).1 < (size G).1 ∧ Prod.Lex (· < ·) (· < ·) (size H) (size G) := by
  apply fibreDrop h small
  intro b hb
  by_cases he : Nonempty ↥(Subtype.val ⁻¹' H.total : Set ↥(H.π ⁻¹' {b}))
  swap
  · have hempty : topologicalKrullDim ↥(Subtype.val ⁻¹' H.total : Set ↥(H.π ⁻¹' {b})) = ⊥ := by
      unfold topologicalKrullDim
      apply Order.krullDim_eq_bot_iff.mpr
      constructor
      intro Z
      obtain ⟨w, _⟩ := Z.isIrreducible.1
      exact he ⟨w⟩
    rw [hempty]
    exact WithBot.bot_lt_coe (s : ENat)
  have hv : parent b ∈ V := by
    obtain ⟨w⟩ := he
    exact inside ⟨b, ⟨w.val.val, w.property, w.val.property⟩, rfl⟩
  let U : Set ↥(G.π ⁻¹' {parent b}) :=
    (chart ∘ Subtype.val) ⁻¹' (PrimeSpectrum.basicOpen B : Set (PrimeSpectrum S))
  obtain ⟨y,hy,ny⟩ := live (parent b) hv
  have op : IsOpen U :=
    (PrimeSpectrum.basicOpen B).isOpen.preimage (cont.comp continuous_subtype_val)
  letI := irr (parent b) hv
  let f : ↥(Subtype.val ⁻¹' H.total : Set ↥(H.π ⁻¹' {b})) → ↥(G.π ⁻¹' {parent b}) :=
    fun w => ⟨ι w.val.val, (aboveBase w.val.val).trans (congrArg parent
      (show H.π w.val.val = b from w.val.property))⟩
  refine fibreAvoidDim (dim (parent b) hv) op ⟨⟨y,hy⟩,ny⟩ f ?_ ?_
  · apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
    exact emb.comp (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
  · intro w hw
    exact hw (closed w.val.val w.property)

#print axioms denominatorEffectiveLex21
end Q473Plus.Effect.FiniteProof.Strat22

