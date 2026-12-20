import SearchEffective23SyntaxDecision
import SearchBasic
import SearchBoundFieldSearch
namespace Q473Plus.Effect.FiniteProof
open Payload Payload.GeometricFamily.Ranked.ChildTags Atlas
attribute [local instance] AtlasFieldDisc.fieldL AtlasFieldDisc.decL AtlasFieldDisc.encL
  AtlasFieldDisc.numberL AtlasFieldDisc.omegaL
set_option synthInstance.maxSize 4500
set_option maxHeartbeats 2500000
variable {K Ω : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {solver : Input × ℤ →. Cut}
    (D : AtlasFieldDisc K Ω solver)

theorem discSolve_eliminate23 :
    D.solve = fieldDecision decideAtlas D.α D.field D.hf := by
  funext q
  exact Bool.eq_iff_iff.mpr ((D.correct q).trans
    (fieldDecision_correct (Ω := Ω) decideAtlas D.α D.field D.hf decideAtlas_correct q).symm)

theorem discGate_eliminate23 {d p : ℕ} (eqs : List (Formula D.L (Fin d)))
    (F : List (Formula D.L (Fin p))) (ok : HasPresentation F)
    (G : Fin d → Formula D.L (Fin p)) (q : Formula D.L (Fin d)) :
    syntaxMapGate D.solve eqs F ok G q = true ↔
      let solve := fun u : Query D.L Empty =>
        decideClosed (eliminateBasic [] [(1,1)]) D.field
          (u.recode (fun r => .coeff (Payload.encode D.α D.hf.2 r).val) Empty.elim)
      (∀ f ∈ eqs, syntaxEquality F ok (f.substitute G) (.coeff 0) = true) ∧
      solve (.some d (Query.rename Sum.inl (.both (patchBase eqs) (.atom (.neg (.zero q)))))) = true ∧
      solve (.all d (Query.rename Sum.inl (.imp (patchBase eqs)
        (.imp (.atom (.neg (.zero q))) (projectedChart F G))))) = true := by
  rw [discSolve_eliminate23 D]
  exact syntaxMapGate_checks23 (fieldDecision decideAtlas D.α D.field D.hf) eqs F ok G q

#print axioms discSolve_eliminate23
#print axioms discGate_eliminate23
end Q473Plus.Effect.FiniteProof
