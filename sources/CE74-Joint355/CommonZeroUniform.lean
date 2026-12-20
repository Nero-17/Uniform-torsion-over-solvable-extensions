import CommonReadySets
import SearchRootLayerInstances
import SearchLeaf19Ready
namespace Q473Plus.Effect.FiniteProof
open Leaf19 Payload Degree SearchProgramRoot Extend19 Payload.GeometricFamily
variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {r : I × Fin D → ℕ}
    (e : ∀ x : I × Fin D, J x.1 × Fin (x.2.val+1) ≃ Fin (r x))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))

include e z P rep in
theorem zeroLayerUniform (zero : cs 0 = scalarValue c) (l : List I) (allI : ∀ i, i ∈ l)
    (dim : ∀ x, tableZero J D F cs f N x (0,(inputChoice J E D x).2)) :
    ∃ B : ℕ, ∀ (L : Type) [Field L] [Algebra (F 0) L] [FiniteDimensional (F 0) L],
      Module.finrank (F 0) L ≤ D → ∀ (Y : Type)
      (chart : (Σ i, points {p | p ∈ (E i).map (decodeEquation c)} L) → Y),
      Function.Surjective chart → Finite Y ∧ Nat.card Y ≤ B := by
  let _ := layerDecidableEq J D
  let _ := layerEncodable J D
  let entry := inputDispatch J E D (startLayer J)
  let test := joinedRules J D (insideCheck J D e F cs f N z P rep) (fun _ _ _ => false)
  let good : LayerNode J D → Prop := fun a => tableZero J D F cs f N a.1 a.2
  let rank : LayerNode J D → ℕ × ℕ := fun _ => (0,0)
  have step : ∀ a, good a → Preparation (rootCheck entry test)
      (entryGood entry good) (entryRank entry rank) (rank a) (.inr a) := by
    rintro ⟨x,a⟩ h
    exact zeroReady J D e F cs f N z P rep x a h
  have init : ∀ x, good (startLayer J (inputChoice J E D x)) := dim
  have roots : ∀ x ∈ (labels l D).map (Sum.inl : ℕ → ℕ ⊕ LayerNode J D), entryGood entry good x := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,_,j,rfl⟩ := (mem_labels_iff l).mp hn
    exact dispatchInitial J E D (startLayer J) good init i j
  let ticket := preparationBatchTicket _ _ _ (entryStep entry test good rank step)
    ((labels l D).map Sum.inl) roots
  refine ⟨batchProgramBound (batchRoot (I := I) Sum.inl D) D
    (post (parseCode (rootCheck entry test)) ticket.val []), ?_⟩
  intro L _ _ _ hd Y chart cover
  exact checkedLayerCount F J E D c cs f N e z P rep (fun _ _ _ => false)
    zero l allI good rank step init (by intros; contradiction) hd chart cover
#print axioms zeroLayerUniform
end Q473Plus.Effect.FiniteProof