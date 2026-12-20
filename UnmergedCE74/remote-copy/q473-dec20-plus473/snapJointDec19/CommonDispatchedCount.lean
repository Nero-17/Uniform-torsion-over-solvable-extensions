import CommonEnteredCount
import SearchRootDispatch
import CommonScopedCheck
namespace Q473Plus.Effect.FiniteProof
open Degree SearchProgramRoot Extend19 Payload.GeometricFamily
variable {K I α : Type} [Field K] [CharZero K] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → K)
    (inner : α → ℕ → Prop) [DecidableEq α] [Encodable α]
    (wrap : InputNode J D → α) (test : α → Instruction (ℕ ⊕ α) → ℕ → Bool)

theorem dispatchedCount (l : List I) (allI : ∀ i, i ∈ l)
    (good : α → Prop) (rank : α → ℕ × ℕ)
    (step : ∀ b, good b → Preparation (rootCheck (inputDispatch J E D wrap) test) (entryGood (inputDispatch J E D wrap) good)
      (entryRank (inputDispatch J E D wrap) rank) (rank b) (.inr b))
    (initial : ∀ x, good (wrap (inputChoice J E D x)))
    (respect : ∀ x m, rootTableOccurs J (scalarValue c) (inputChoice J E D x) m →
      inner (wrap (inputChoice J E D x)) m)
    (sound : ∀ a u t, test a u t = true → ∀ m, inner a m →
      sampleCheck (nativeRootOccurs (fun i => (E i).map (decodeEquation c)) D inner) m u)
    {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    (hd : Module.finrank K L ≤ D) {Y : Type}
    (chart : (Σ i, points {p | p ∈ (E i).map (decodeEquation c)} L) → Y) (cover : Function.Surjective chart) :
    let start : ∀ x ∈ (labels l D).map (Sum.inl : ℕ → ℕ ⊕ α), entryGood (inputDispatch J E D wrap) good x := by
      intro x hx
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hx
      obtain ⟨i,_,j,rfl⟩ := (mem_labels_iff l).mp hn
      exact dispatchInitial J E D wrap good initial i j
    Finite Y ∧ Nat.card Y ≤ batchProgramBound (batchRoot (I := I) Sum.inl D) D
      (post (parseCode (rootCheck (inputDispatch J E D wrap) test))
        (preparationBatchTicket _ _ _ (entryStep (inputDispatch J E D wrap) test good rank step)
          ((labels l D).map Sum.inl) start).val []) := by
  exact enteredCount (fun i => (E i).map (decodeEquation c)) D inner (inputDispatch J E D wrap) test l allI good rank step
    (dispatchInitial J E D wrap good initial) (dispatchEqn J E D wrap c inner respect) sound hd chart cover
#print axioms dispatchedCount
end Q473Plus.Effect.FiniteProof