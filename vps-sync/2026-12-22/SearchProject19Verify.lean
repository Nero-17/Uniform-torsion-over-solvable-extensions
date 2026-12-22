import SearchProject19Cross

namespace Q473Plus.Effect.FiniteProof
open Leaf19 Payload Degree SearchProgramRoot Extend19 Payload.GeometricFamily
open scoped Classical

def project19Check {A : Type} [DecidableEq A]
    (read : A → ℕ → Option (A × List A)) (a : A)
    (u : Instruction (ℕ ⊕ A)) (t : ℕ) : Bool :=
  match read a t, u with
  | some (b,fs), .project b' fs' => decide (b' = .inr b ∧ fs' = fs.map Sum.inr)
  | _, _ => false

structure Project19Fibre {A : Type} (occ : A → ℕ → Prop)
    (b : A) (fs : List A) (m : ℕ) where
  s : Finset ℕ
  card : m = s.card
  op : List ℕ → Prop
  bad : List ℕ → Finset ℕ
  Y : Type
  G : Type
  T : Type
  graph : List ℕ → Y → Prop
  act : G → Y → Y
  target : Set Y
  exception : T → Set Y
  receipt : T → Prop
  answer : T
  checked : receipt answer
  sound : ∀ u, receipt u → ∀ y ∈ target, (∀ σ, act σ y = y) → y ∈ exception u
  base : ¬ op [] → occ b s.card
  step : ∀ xs : List ℕ, xs.length < fs.length → (∀ x ∈ xs, x ∈ s) →
    op xs → (∀ x, x ∈ bad xs ↔ x ∈ s ∧ ¬ op (x :: xs)) ∧
      occ (fs[xs.length]?.getD b) (bad xs).card
  last : ∀ xs : List ℕ, xs.length = fs.length → (∀ x ∈ xs, x ∈ s) →
    op xs → (∃! y, graph xs y) ∧
      (∀ y, graph xs y → y ∈ target ∧ y ∉ exception answer) ∧
      (∀ σ y, graph xs y → graph xs (act σ y))

variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)]
    [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)]
    [Encodable I] [Fintype I] (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)

theorem project19Safe [DecidableEq (LayerNode J D)]
    (read : LayerNode J D → ℕ → Option (LayerNode J D × List (LayerNode J D)))
    (realize : ∀ a t b fs, read a t = some (b,fs) → ∀ m, layerNodeOcc J F cs f N a m →
      Nonempty (Project19Fibre (layerNodeOcc J F cs f N) b fs m))
    (a : LayerNode J D) (u : Instruction (ℕ ⊕ LayerNode J D)) (t : ℕ)
    (h : project19Check read a u t = true) (m : ℕ) (hm : layerNodeOcc J F cs f N a m) :
    sampleCheck (nativeRootOccurs (fun i => (E i).map (decodeEquation c)) D
      (layerNodeOcc J F cs f N)) m u := by
  cases hr : read a t with
  | none => simp [project19Check, hr] at h
  | some p =>
    obtain ⟨b, fs⟩ := p
    cases u <;> simp only [project19Check, hr, Bool.false_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨w⟩ := realize a t b fs hr m hm
    rw [w.card]
    exact project19Cross F J E D c cs f N b fs w.s w.op w.bad w.graph w.act
      w.target w.exception w.receipt w.answer w.checked w.sound w.base w.step w.last

#print axioms project19Safe
end Q473Plus.Effect.FiniteProof
