import SearchQE
namespace Q473Plus.Effect.FiniteProof
open Payload Atlas

theorem fieldDecision_normalize23 {L : Type} [Field L] [NumberField L] [DecidableEq L]
    (left right : Coeff → Query Coeff Empty → Bool)
    (hl : QEAnswers left) (hr : QEAnswers right)
    (α β : L) (f g : Coeff) (ha : Payload.Represents f α) (hb : Payload.Represents g β) :
    fieldDecision left α f ha = fieldDecision right β g hb := by
  funext q
  have equiv := (fieldDecision_correct (Ω := AlgebraicClosure L) left α f ha hl q).trans
    (fieldDecision_correct (Ω := AlgebraicClosure L) right β g hb hr q).symm
  cases h : fieldDecision left α f ha q <;> cases k : fieldDecision right β g hb q <;>
    simp_all only [Bool.false_eq_true, iff_true, true_iff, not_true_eq_false]

#print axioms fieldDecision_normalize23
end Q473Plus.Effect.FiniteProof
