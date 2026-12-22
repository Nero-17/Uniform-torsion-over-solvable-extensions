import AtlasStrat23FibreDrop

namespace Q473Plus.Effect.FiniteProof.Strat22
open AlgebraicGeometry TopologicalSpace Topology Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
variable {K : Type} [Field K]

theorem fibreAvoidDim {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [IrreducibleSpace Y] {s : ℕ} (dim : topologicalKrullDim Y ≤ s)
    {U : Set Y} (op : IsOpen U) (ne : U.Nonempty)
    (f : X → Y) (hf : IsInducing f) (avoid : ∀ x, f x ∉ U) :
    topologicalKrullDim X < s := by
  let g : X → ↥(Uᶜ) := fun x => ⟨f x, avoid x⟩
  have hg : IsInducing g := by
    apply (Topology.IsInducing.of_comp_iff Topology.IsInducing.subtypeVal).mp
    exact hf
  exact lt_of_le_of_lt hg.topologicalKrullDim_le (complement_dim_lt dim op ne)

theorem fibreOpenDrop {G H : GeometricFamily K} (h : Good H) {s : ℕ}
    (small : s < (size G).1)
    (parent : H.B → G.B)
    (irr : ∀ b ∈ H.base, IrreducibleSpace ↥(G.π ⁻¹' {parent b}))
    (dim : ∀ b ∈ H.base, topologicalKrullDim ↥(G.π ⁻¹' {parent b}) ≤ s)
    (cut : ∀ b ∈ H.base, ∃ U : Set ↥(G.π ⁻¹' {parent b}), IsOpen U ∧ U.Nonempty ∧
      ∃ f : ↥(Subtype.val ⁻¹' H.total : Set ↥(H.π ⁻¹' {b})) → ↥(G.π ⁻¹' {parent b}),
        IsInducing f ∧ ∀ x, f x ∉ U) :
    (size H).1 < (size G).1 ∧ Prod.Lex (· < ·) (· < ·) (size H) (size G) := by
  apply fibreDrop h small
  intro b hb
  letI := irr b hb
  obtain ⟨U,op,ne,f,hf,avoid⟩ := cut b hb
  exact fibreAvoidDim (dim b hb) op ne f hf avoid

#print axioms fibreOpenDrop
end Q473Plus.Effect.FiniteProof.Strat22
