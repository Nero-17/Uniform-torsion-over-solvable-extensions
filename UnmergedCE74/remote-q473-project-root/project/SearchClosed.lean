import SearchZeroEnd
import SearchElim
namespace Q473Plus.Effect.FiniteProof
open Payload Atlas

def decideClosed (step : ∀ {J : Type}, Basic Coeff (Option J) → Test Coeff J)
    (field : Coeff) (q : Query Coeff Empty) : Bool :=
  decideTest (zeroFormula field) (eliminate [(1,1)] step q)

theorem closed_correct (step : ∀ {J : Type}, Basic Coeff (Option J) → Test Coeff J)
    (ok : ∀ {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
      (α : L) {J : Type} (b : Basic Coeff (Option J)) (x : J → Ω),
      (step b).holds (Payload.value α) x ↔ ∃ y : Ω, b.holds (Payload.value α)
        (fun i => Option.elim i y x)) : QEAnswers (decideClosed step) := by
  intro L Ω _ _ _ _ _ α field rep q
  have one : Payload.value α [(1,1)] = 1 := by simp [Payload.value]
  unfold decideClosed
  rw [decideTest_spec (Payload.value α) _ (zeroFormula_correct (Ω := Ω) α field rep)]
  exact eliminate_spec _ step (Payload.value α) one (fun b x => ok α b x) q _
#print axioms closed_correct
end Q473Plus.Effect.FiniteProof
