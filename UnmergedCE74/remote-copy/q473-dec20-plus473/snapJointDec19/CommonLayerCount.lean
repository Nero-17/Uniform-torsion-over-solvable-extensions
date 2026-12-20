import CommonLayerDispatch
namespace Q473Plus.Effect.FiniteProof
open Degree SearchProgramRoot Extend19 Payload.GeometricFamily
variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [CharZero (F 0)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (check : ∀ x : I × Fin D, LayerTables J x → Instruction (LayerTables J x) → ℕ → Bool)
    (cross : LayerNode J D → Instruction (ℕ ⊕ LayerNode J D) → ℕ → Bool)

def joinedRules (a : LayerNode J D) (u : Instruction (ℕ ⊕ LayerNode J D)) (t : ℕ) :=
  checkWithin check a u t || cross a u t

theorem layerCount [DecidableEq (LayerNode J D)] [Encodable (LayerNode J D)] (zero : cs 0 = scalarValue c) (l : List I) (allI : ∀ i, i ∈ l)
    (good : (LayerNode J D) → Prop) (rank : (LayerNode J D) → ℕ × ℕ)
    (step : ∀ b, good b → Preparation (rootCheck (inputDispatch J E D (startLayer J)) (joinedRules J D check cross)) (entryGood (inputDispatch J E D (startLayer J)) good)
      (entryRank (inputDispatch J E D (startLayer J)) rank) (rank b) (.inr b))
    (initial : ∀ x, good ((startLayer J) (inputChoice J E D x)))
    (insideSafe : ∀ x a u t, check x a u t = true → ∀ k, layerTablesOcc J F cs f N x a k →
      sampleCheck (layerTablesOcc J F cs f N x) k u)
    (crossSafe : ∀ a u t, cross a u t = true → ∀ m, (layerNodeOcc J F cs f N) a m →
      sampleCheck (nativeRootOccurs (fun i => (E i).map (decodeEquation c)) D (layerNodeOcc J F cs f N)) m u)
    {L : Type} [Field L] [Algebra (F 0) L] [FiniteDimensional (F 0) L]
    (hd : Module.finrank (F 0) L ≤ D) {Y : Type}
    (chart : (Σ i, points {p | p ∈ (E i).map (decodeEquation c)} L) → Y) (cover : Function.Surjective chart) :
    let start : ∀ x ∈ (labels l D).map (Sum.inl : ℕ → ℕ ⊕ (LayerNode J D)), entryGood (inputDispatch J E D (startLayer J)) good x := by
      intro x hx
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hx
      obtain ⟨i,_,j,rfl⟩ := (mem_labels_iff l).mp hn
      exact dispatchInitial J E D (startLayer J) good initial i j
    Finite Y ∧ Nat.card Y ≤ batchProgramBound (batchRoot (I := I) Sum.inl D) D
      (post (parseCode (rootCheck (inputDispatch J E D (startLayer J)) (joinedRules J D check cross)))
        (preparationBatchTicket _ _ _ (entryStep (inputDispatch J E D (startLayer J)) (joinedRules J D check cross) good rank step)
          ((labels l D).map Sum.inl) start).val []) := by
  refine dispatchedCount J E D c (layerNodeOcc J F cs f N) (startLayer J) (joinedRules J D check cross) l allI good rank step initial
    (fun x => startLayerSound J F cs f N c zero (inputChoice J E D x)) ?_ hd chart cover
  intro a u t ok m hm
  rcases Bool.or_eq_true_iff.mp ok with h | h
  · exact checkWithinSound check (layerTablesOcc J F cs f N)
      (nativeRootOccurs (fun i => (E i).map (decodeEquation c)) D (layerNodeOcc J F cs f N))
      (fun _ _ => rfl) insideSafe a u t h m hm
  · exact crossSafe a u t h m hm
#print axioms layerCount
end Q473Plus.Effect.FiniteProof