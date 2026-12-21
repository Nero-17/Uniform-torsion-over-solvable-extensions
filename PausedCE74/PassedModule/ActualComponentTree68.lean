import ComponentTree65
import ComponentCover65

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked Strat22 Topology TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem actualComponentTree68 {K : Type} [Field K] {G C : GeometricFamily K}
    (p : Good G) (c : Good C) (hr : 0 < (size G).1)
    (live : ∀ x : C.X, ∃ b ∈ G.base,
      let F := ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {b}))
      let D := ↥(Subtype.val ⁻¹' C.total : Set ↥(C.π ⁻¹' {C.π x}))
      NoetherianSpace F ∧ ∃ U : Set F, IsOpen U ∧
        (∀ A ∈ irreducibleComponents F, (size G).1.pred ≤ topologicalKrullDim ↥A →
          (A ∩ U).Nonempty) ∧
        ∃ f : D → ↥(Uᶜ : Set F), IsInducing f) :
    Prod.Lex (· < ·) (· < ·) (size C) (size G) := by
  apply componentTree65 p c hr
  intro x
  obtain ⟨b,hb,noeth,U,op,hit,f,hf⟩ := live x
  letI := noeth
  let F := ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {b}))
  obtain ⟨S,eq,cover,specs,_⟩ := componentCover65 F
  refine ⟨b,hb,S,U,op,fun A h => (specs A h).2,cover,?_,?_,f,hf⟩
  · intro A h
    exact isIrreducible_iff_irreducibleSpace.mp (specs A h).1
  · intro A h
    by_cases small : topologicalKrullDim ↥A < (size G).1.pred
    · exact Or.inl small
    · apply Or.inr
      apply hit A _ (le_of_not_gt small)
      rw [← eq]
      exact h

#print axioms actualComponentTree68
end Q473Plus.Effect.FiniteProof.Strat23Support
