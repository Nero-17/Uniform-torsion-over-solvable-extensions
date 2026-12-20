import AtlasPowerLocal
import AtlasStrat23FibreOpen

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry TopologicalSpace Topology

theorem Stage.sampleExceptionalDrop {k : Type} [Field k] {a : Ranked k}
    {n : ℕ} (s : Stage a n) (h : s.Valid) (i : Fin n) (r : ℕ) :
    let F := a.family.powers.fibrePart s.V i.val
    F.base ⊆ F.π '' (F.total)ᶜ →
    ∀ b ∈ F.base, IrreducibleSpace ↥(F.π ⁻¹' {b}) →
      topologicalKrullDim ↥(F.π ⁻¹' {b}) ≤ r →
      topologicalKrullDim ↥(Subtype.val ⁻¹' F.total : Set ↥(F.π ⁻¹' {b})) < r := by
  intro F proj b hb irr dim
  letI := irr
  have cl : IsClosed F.total := (h.op _ i.isLt).1.isClosed_compl
  obtain ⟨x, hx, he⟩ := proj hb
  have ne : (Subtype.val ⁻¹' (F.total)ᶜ : Set ↥(F.π ⁻¹' {b})).Nonempty :=
    ⟨⟨x, he⟩, hx⟩
  exact Q473Plus.Effect.FiniteProof.Strat22.fibreAvoidDim dim
    (cl.isOpen_compl.preimage continuous_subtype_val) ne
    Subtype.val IsInducing.subtypeVal (fun y hy => hy y.property)

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
