import ComponentDim65
import ComponentClosedDim65
import Q473StrataInnerRank

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked Strat22 Topology
open Q473.Strata
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem componentTree65 {K : Type} [Field K] {G C : GeometricFamily K}
    (p : Good G) (c : Good C) (hr : 0 < (size G).1)
    (live : ∀ x : C.X, ∃ b ∈ G.base,
      let F := ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {b}))
      let D := ↥(Subtype.val ⁻¹' C.total : Set ↥(C.π ⁻¹' {C.π x}))
      ∃ (S : Finset (Set F)) (U : Set F), IsOpen U ∧
        (∀ A ∈ S, IsClosed A) ∧ (∀ z : F, ∃ A ∈ S, z ∈ A) ∧
        (∀ A ∈ S, IrreducibleSpace ↥A) ∧
        (∀ A ∈ S, topologicalKrullDim ↥A < (size G).1.pred ∨ (A ∩ U).Nonempty) ∧
        ∃ f : D → ↥(Uᶜ : Set F), IsInducing f) :
    Prod.Lex (· < ·) (· < ·) (size C) (size G) := by
  obtain ⟨⟨A,r,d,bd,fd⟩,e,ha,rank⟩ := attained p
  change A = G at e
  subst A
  have er : r = (size G).1 := congrArg Prod.fst rank
  apply innerStrictSize24 (G := G) c hr
  intro x
  obtain ⟨b,hb,S,U,op,closed,cover,irr,hit,f,hf⟩ := live x
  have parent := fd b hb
  rw [er] at parent
  have parts := componentDim65 S U op (size G).1 parent irr hit
  exact lt_of_le_of_lt hf.topologicalKrullDim_le
    (finiteClosedCoverDim65 S U (size G).1.pred closed cover parts)

#print axioms componentTree65
end Q473Plus.Effect.FiniteProof.Strat23Support
