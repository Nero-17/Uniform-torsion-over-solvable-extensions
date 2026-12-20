import SearchProject19Graph
import CommonCheckedLayer

namespace Q473Plus.Effect.FiniteProof
open Leaf19 Payload Degree SearchProgramRoot Extend19 Payload.GeometricFamily
open scoped Classical

private theorem project19Index {A : Type} (fs : List A) (i : ℕ) (b : A) :
    ((fs.map (Sum.inr : A → ℕ ⊕ A))[i]?).getD (.inr b) =
      Sum.inr (fs[i]?.getD b) := by
  rw [List.getElem?_map]
  cases fs[i]? <;> rfl

variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)]
    [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)]
    [Encodable I] [Fintype I] (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)

theorem project19Cross {Y G T : Type}
    (b : LayerNode J D) (fs : List (LayerNode J D))
    (s : Finset ℕ) (op : List ℕ → Prop) (bad : List ℕ → Finset ℕ)
    (graph : List ℕ → Y → Prop) (act : G → Y → Y)
    (target : Set Y) (exception : T → Set Y) (receipt : T → Prop)
    (t : T) (checked : receipt t)
    (sound : ∀ u, receipt u → ∀ y ∈ target, (∀ σ, act σ y = y) → y ∈ exception u)
    (base : ¬ op [] → layerNodeOcc J F cs f N b s.card)
    (step : ∀ xs : List ℕ, xs.length < fs.length → (∀ x ∈ xs, x ∈ s) →
      op xs → (∀ x, x ∈ bad xs ↔ x ∈ s ∧ ¬ op (x :: xs)) ∧
        layerNodeOcc J F cs f N (fs[xs.length]?.getD b) (bad xs).card)
    (last : ∀ xs : List ℕ, xs.length = fs.length → (∀ x ∈ xs, x ∈ s) →
      op xs → (∃! y, graph xs y) ∧
        (∀ y, graph xs y → y ∈ target ∧ y ∉ exception t) ∧
        (∀ σ y, graph xs y → graph xs (act σ y))) :
    sampleCheck (nativeRootOccurs (fun i => (E i).map (decodeEquation c)) D
      (layerNodeOcc J F cs f N)) s.card (.project (.inr b) (fs.map Sum.inr)) := by
  refine project19Sample _ _ _ s op bad graph act target exception receipt t checked sound
    base ?_ ?_
  · intro xs hlen hs ho
    rw [List.length_map] at hlen
    rw [project19Index]
    exact step xs hlen hs ho
  · intro xs hlen hs ho
    rw [List.length_map] at hlen
    exact last xs hlen hs ho

#print axioms project19Cross
end Q473Plus.Effect.FiniteProof
