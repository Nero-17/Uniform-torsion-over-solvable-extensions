import SearchProject21CurrentGeo
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19
abbrev RowSlots (β ι : Type) (n : ℕ) := (β ⊕ (Fin n × ι)) ⊕ ι

variable {β ι δ κ K : Type} {n w : ℕ} [Field K]

def prefixVector (xs : List ℕ) (p : ℕ → ι → K) :
    Fin xs.length × ι → K :=
  fun z => p (xs.get z.1) z.2

theorem prefixVector_cons_head (x : ℕ) (xs : List ℕ) (p : ℕ → ι → K) (j : ι) :
    prefixVector (x :: xs) p (0, j) = p x j := rfl

theorem prefixVector_cons_tail (x : ℕ) (xs : List ℕ) (p : ℕ → ι → K)
    (i : Fin xs.length) (j : ι) :
    prefixVector (x :: xs) p (i.succ, j) = prefixVector xs p (i, j) := rfl

def sourceSlots (e : RowSlots β ι n ≃ Fin w) : β ⊕ ι → Fin w :=
  Sum.elim (fun b => e (.inl (.inl b))) (fun i => e (.inr i))

def projectionSlots (e : RowSlots β ι n ≃ Fin w)
    (base : δ → β ⊕ (Fin n × ι)) (point : κ → ι) : δ ⊕ κ → Fin w :=
  Sum.elim (fun d => e (.inl (base d))) (fun k => e (.inr (point k)))

def orderedBase (xs : List ℕ) (b : β → K) (p : ℕ → ι → K) :
    β ⊕ (Fin xs.length × ι) → K := Sum.elim b (prefixVector xs p)

noncomputable def orderedRow (xs : List ℕ) (b : β → K) (p : ℕ → ι → K)
    (e : RowSlots β ι xs.length ≃ Fin w) (j : ℕ) :=
  flatRow e (Sum.elim (orderedBase xs b p) (p j))

theorem orderedSource (xs : List ℕ) (b : β → K) (p : ℕ → ι → K)
    (e : RowSlots β ι xs.length ≃ Fin w) (j : ℕ) :
    orderedRow xs b p e j ∘ sourceSlots e =
      algebraMap K (AlgebraicClosure K) ∘ Sum.elim b (p j) := by
  funext i
  cases i <;> simp [sourceSlots,orderedRow,flatRow,orderedBase]

theorem orderedProjection (xs : List ℕ) (b : β → K) (p : ℕ → ι → K)
    (e : RowSlots β ι xs.length ≃ Fin w) (j : ℕ)
    (base : δ → β ⊕ (Fin xs.length × ι)) (point : κ → ι) :
    orderedRow xs b p e j ∘ projectionSlots e base point =
      algebraMap K (AlgebraicClosure K) ∘
        Sum.elim (orderedBase xs b p ∘ base) (p j ∘ point) := by
  funext i
  cases i <;> simp [projectionSlots,orderedRow,flatRow]

#print axioms orderedProjection
#print axioms orderedSource
end Q473Plus.Effect.FiniteProof.Project19
