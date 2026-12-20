import SearchLeaf19Inside
import CommonScopedReady
namespace Q473Plus.Effect.FiniteProof
open Leaf19 Payload Degree SearchProgramRoot Extend19 Payload.GeometricFamily
variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {r : I × Fin D → ℕ}
    (e : ∀ x : I × Fin D, J x.1 × Fin (x.2.val+1) ≃ Fin (r x))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))
    (cross : LayerNode J D → Instruction (ℕ ⊕ LayerNode J D) → ℕ → Bool)

theorem checkedLayerCount [DecidableEq (LayerNode J D)] [Encodable (LayerNode J D)] (zero : cs 0 = scalarValue c) (l : List I) (allI : ∀ i, i ∈ l)
    (good : (LayerNode J D) → Prop) (rank : (LayerNode J D) → ℕ × ℕ)
    (step : ∀ b, good b → Preparation (rootCheck (inputDispatch J E D (startLayer J)) (joinedRules J D (insideCheck J D e F cs f N z P rep) cross)) (entryGood (inputDispatch J E D (startLayer J)) good)
      (entryRank (inputDispatch J E D (startLayer J)) rank) (rank b) (.inr b))
    (initial : ∀ x, good ((startLayer J) (inputChoice J E D x)))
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
      (post (parseCode (rootCheck (inputDispatch J E D (startLayer J)) (joinedRules J D (insideCheck J D e F cs f N z P rep) cross)))
        (preparationBatchTicket _ _ _ (entryStep (inputDispatch J E D (startLayer J)) (joinedRules J D (insideCheck J D e F cs f N z P rep) cross) good rank step)
          ((labels l D).map Sum.inl) start).val []) := by
  exact layerCount F J E D c cs f N (insideCheck J D e F cs f N z P rep) cross zero l allI good rank step initial
    (insideSafe J D e F cs f N z P rep) crossSafe hd chart cover
#print axioms checkedLayerCount
end Q473Plus.Effect.FiniteProof