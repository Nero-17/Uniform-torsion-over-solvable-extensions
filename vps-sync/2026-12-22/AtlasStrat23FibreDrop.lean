import AtlasStrat22Rank

namespace Q473Plus.Effect.FiniteProof.Strat22
open AlgebraicGeometry Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
variable {K : Type} [Field K]

theorem leastFibreBound {H : GeometricFamily K} (h : Good H) (s : ℕ)
    (bound : ∀ b ∈ H.base, topologicalKrullDim
      ↥(Subtype.val ⁻¹' H.total : Set ↥(H.π ⁻¹' {b})) < s) :
    (size H).1 ≤ s := by
  obtain ⟨⟨A,r,d,bd,fd⟩,e,t⟩ := h
  change A = H at e
  subst A
  let c : Ranked K := ⟨H,s,d,bd,bound⟩
  have u : AtlasLocal c :=
    ⟨t.good,t.t,t.π,t.compact,t.compactBase,t.base,t.total,t.dim⟩
  exact (least c rfl u).1

theorem fibreDrop {G H : GeometricFamily K} (h : Good H) {s : ℕ}
    (small : s < (size G).1)
    (bound : ∀ b ∈ H.base, topologicalKrullDim
      ↥(Subtype.val ⁻¹' H.total : Set ↥(H.π ⁻¹' {b})) < s) :
    (size H).1 < (size G).1 ∧ Prod.Lex (· < ·) (· < ·) (size H) (size G) := by
  have drop := lt_of_le_of_lt (leastFibreBound h s bound) small
  exact ⟨drop, Prod.Lex.left _ _ drop⟩

#print axioms leastFibreBound
#print axioms fibreDrop
end Q473Plus.Effect.FiniteProof.Strat22
