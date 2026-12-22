import SearchEffective23Poly
import SearchEffective23ClosedUse
namespace Q473Plus.Effect.FiniteProof
open Polynomial Payload Atlas
variable {L : Type} [Field L] [NumberField L] [DecidableEq L]
    (α : L) (f : Coeff) (rep : Payload.Represents f α)
    (v : List ℚ) (minimal : vectorPoly23 v = minpoly ℚ α)
    (vectors : L → List ℚ) (eval : ∀ x, aeval α (vectorPoly23 (vectors x)) = x)

include minimal eval in
theorem vectorSolver23 :
    fieldDecision decideAtlas α f rep =
      canonicalSolver23 (vectorCode23 v) (fun x => vectorCode23 (vectors x)) := by
  apply fieldDecision_closed23
  · rw [rep.1,vectorDecode23,minimal]
  · intro x
    rw [← decode_value,vectorDecode23]
    exact eval x

include minimal eval rep in
theorem vectorSolver_empty23 {Ω : Type} [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
    (q : Query L Empty) :
    canonicalSolver23 (vectorCode23 v) (fun x => vectorCode23 (vectors x)) q = true ↔
      Query.holds id q (Empty.elim : Empty → Ω) := by
  rw [← vectorSolver23 α f rep v minimal vectors eval]
  exact fieldDecision_correct decideAtlas α f rep decideAtlas_correct q

#print axioms vectorSolver23
#print axioms vectorSolver_empty23
end Q473Plus.Effect.FiniteProof
