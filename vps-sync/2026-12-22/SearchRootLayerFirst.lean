import SearchRootLayerInstances
import SearchRootFirst
namespace Q473Plus.Effect.FiniteProof
open SearchProgramRoot Extend19
variable {I : Type} [DecidableEq I] [Encodable I]
    (J : I → Type) [∀ i, DecidableEq (J i)] [∀ i, Encodable (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ)
    (check : ∀ x : I × Fin D, LayerTables J x → Instruction (LayerTables J x) → ℕ → Bool)
    (cross : LayerNode J D → Instruction (ℕ ⊕ LayerNode J D) → ℕ → Bool)

theorem layerFirst (l : List I) (good : LayerNode J D → Prop)
    (rank : LayerNode J D → ℕ × ℕ)
    (step : letI := layerDecidableEq J D
            ∀ b, good b → Preparation (rootCheck (inputDispatch J E D (startLayer J)) (joinedRules J D check cross))
      (entryGood (inputDispatch J E D (startLayer J)) good)
      (entryRank (inputDispatch J E D (startLayer J)) rank) (rank b) (.inr b))
    (initial : ∀ x, good (startLayer J (inputChoice J E D x))) :
    letI := layerDecidableEq J D
    letI := layerEncodable J D
    let roots := (labels l D).map (Sum.inl : ℕ → ℕ ⊕ LayerNode J D)
    let start : ∀ x ∈ roots, entryGood (inputDispatch J E D (startLayer J)) good x := by
      intro x hx
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hx
      obtain ⟨i,_,j,rfl⟩ := (mem_labels_iff l).mp hn
      exact dispatchInitial J E D (startLayer J) good initial i j
    let verify := rootCheck (inputDispatch J E D (startLayer J)) (joinedRules J D check cross)
    let decode := fun i => (Encodable.decode (α := List ℕ) i).getD []
    let ticket := preparationBatchTicket _ _ _ (entryStep (inputDispatch J E D (startLayer J))
      (joinedRules J D check cross) good rank step) roots start
    ∃ n, ticket.val = decode n ∧
      (∀ x ∈ roots, x ∈ (post (parseCode verify) (decode n) []).map Prod.fst) ∧
      ∀ k < n, ¬ (∀ x ∈ roots, x ∈ (post (parseCode verify) (decode k) []).map Prod.fst) := by
  letI := layerDecidableEq J D
  letI := layerEncodable J D
  let entry := inputDispatch J E D (startLayer J)
  let test := joinedRules J D check cross
  apply postBatchFirst (parseCode (rootCheck entry test))
    ((labels l D).map (Sum.inl : ℕ → ℕ ⊕ LayerNode J D)) _ []

#print axioms layerFirst
end Q473Plus.Effect.FiniteProof
