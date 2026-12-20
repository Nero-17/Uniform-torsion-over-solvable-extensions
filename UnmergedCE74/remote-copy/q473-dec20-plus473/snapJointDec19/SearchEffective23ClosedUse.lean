import SearchEffective23Closed
import SearchEffective23SyntaxDecision
namespace Q473Plus.Effect.FiniteProof
open Payload Atlas Payload.GeometricFamily.Ranked.ChildTags
variable {L : Type} [Field L] [NumberField L] [DecidableEq L]
    (α : L) (field canonical : Coeff) (rep : Payload.Represents field α)
    (same : decodeCoeff field = decodeCoeff canonical)
    (encode : L → Coeff) (value : ∀ x, Payload.value α (encode x) = x)

def canonicalSolver23 (canonical : Coeff) (encode : L → Coeff) (q : Query L Empty) :=
  decideTest (zeroFormula canonical)
    (eliminate [(1,1)] (eliminateBasic [] [(1,1)])
      (q.recode (fun r => .coeff (encode r)) Empty.elim))

include same value in
theorem fieldDecision_closed23 :
    fieldDecision decideAtlas α field rep = canonicalSolver23 canonical encode := by
  have mon : (decodeCoeff field).Monic := by
    rw [rep.1]
    exact minpoly.monic ((IsAlgebraic.of_finite ℚ α).isIntegral)
  funext q
  rw [fieldDecision_representatives23 decideAtlas α field rep decideAtlas_correct encode value,
    closedCode_eq23 field canonical mon same]
  rfl

include same value rep in
theorem canonicalSolver_empty23 {Ω : Type} [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
    (q : Query L Empty) :
    canonicalSolver23 canonical encode q = true ↔ Query.holds id q (Empty.elim : Empty → Ω) := by
  rw [← fieldDecision_closed23 α field canonical rep same encode value]
  exact fieldDecision_correct decideAtlas α field rep decideAtlas_correct q

include same value in
theorem syntaxMapGate_closed23 [Encodable L] {d p : ℕ} (eqs : List (Formula L (Fin d)))
    (F : List (Formula L (Fin p))) (ok : HasPresentation F) :
    syntaxMapGate (fieldDecision decideAtlas α field rep) eqs F ok =
      syntaxMapGate (canonicalSolver23 canonical encode) eqs F ok := by
  rw [fieldDecision_closed23 α field canonical rep same encode value]

#print axioms fieldDecision_closed23
#print axioms canonicalSolver_empty23
#print axioms syntaxMapGate_closed23
end Q473Plus.Effect.FiniteProof
