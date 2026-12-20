import SearchRootWideInstances
import SearchRootFirst
namespace Q473Plus.Effect.FiniteProof
open SearchProgramRoot Extend19
variable {I : Type} [DecidableEq I] [Encodable I]
    (J : I → Type) [∀ i, DecidableEq (J i)] [∀ i, Encodable (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ)
    (test : wideNode J D → Instruction (ℕ ⊕ wideNode J D) → ℕ → Bool)

theorem wideFirst (l : List I) (good : wideNode J D → Prop)
    (rank : wideNode J D → ℕ × ℕ)
    (step : letI := wideDecidableEq J D
            ∀ b, good b → Preparation (rootCheck (inputDispatch J E D (wideStart J)) (test))
      (entryGood (inputDispatch J E D (wideStart J)) good)
      (entryRank (inputDispatch J E D (wideStart J)) rank) (rank b) (.inr b))
    (initial : ∀ x, good (wideStart J (inputChoice J E D x))) :
    letI := wideDecidableEq J D
    letI := wideEncodable J D
    let roots := (labels l D).map (Sum.inl : ℕ → ℕ ⊕ wideNode J D)
    let start : ∀ x ∈ roots, entryGood (inputDispatch J E D (wideStart J)) good x := by
      intro x hx
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hx
      obtain ⟨i,_,j,rfl⟩ := (mem_labels_iff l).mp hn
      exact dispatchInitial J E D (wideStart J) good initial i j
    let verify := rootCheck (inputDispatch J E D (wideStart J)) (test)
    let decode := fun i => (Encodable.decode (α := List ℕ) i).getD []
    let ticket := preparationBatchTicket _ _ _ (entryStep (inputDispatch J E D (wideStart J))
      (test) good rank step) roots start
    ∃ n, ticket.val = decode n ∧
      (∀ x ∈ roots, x ∈ (post (parseCode verify) (decode n) []).map Prod.fst) ∧
      ∀ k < n, ¬ (∀ x ∈ roots, x ∈ (post (parseCode verify) (decode k) []).map Prod.fst) := by
  letI := wideDecidableEq J D
  letI := wideEncodable J D
  let entry := inputDispatch J E D (wideStart J)
  apply postBatchFirst (parseCode (rootCheck entry test))
    ((labels l D).map (Sum.inl : ℕ → ℕ ⊕ wideNode J D)) _ []

#print axioms wideFirst
end Q473Plus.Effect.FiniteProof

