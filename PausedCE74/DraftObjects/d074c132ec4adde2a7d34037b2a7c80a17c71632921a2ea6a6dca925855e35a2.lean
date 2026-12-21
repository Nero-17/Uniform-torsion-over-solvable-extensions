import Q473SamplesDrop

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry TopologicalSpace FiniteProof.Strat22

theorem Stage.badFibreRank {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid) (i : Fin n) (r : ℕ) :
    let F := a.family.powers.fibrePart s.V i.val
    Good F → r < (size a.family).1 →
    F.base ⊆ F.π '' (F.total)ᶜ →
    (∀ b ∈ F.base, IrreducibleSpace ↥(F.π ⁻¹' {b})) →
    (∀ b ∈ F.base, topologicalKrullDim ↥(F.π ⁻¹' {b}) ≤ r) →
    (size F).1 < (size a.family).1 ∧
      Prod.Lex (· < ·) (· < ·) (size F) (size a.family) := by
  intro F good small projected irr dim
  apply fibreDrop good small
  intro b hb
  exact s.sampleExceptionalDrop h i r projected b hb (irr b hb) (dim b hb)

#print axioms Stage.badFibreRank
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
