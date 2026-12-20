import SearchProject21Ordered
namespace Q473Plus.Effect.FiniteProof.Project19
open Atlas Atlas.Query
variable {β ι K : Type} [Field K] {n w : ℕ}

abbrev PrefixSlots (β ι : Type) (n : ℕ) := β ⊕ (Fin n × ι)

def insertHead (e : RowSlots β ι n ≃ Fin w) : PrefixSlots β ι (n+1) → Fin w :=
  Sum.elim (fun b => e (.inl (.inl b))) (fun v =>
    Fin.cases (e (.inr v.2)) (fun i => e (.inl (.inr (i,v.2)))) v.1)

def orderedOpen (b : β → K) (p : ℕ → ι → K)
    (q : ∀ i, Query K (PrefixSlots β ι i)) (xs : List ℕ) : Prop :=
  holds id (q xs.length) (algebraMap K (AlgebraicClosure K) ∘ orderedBase xs b p)

theorem orderedPrior (xs : List ℕ) (b : β → K) (p : ℕ → ι → K)
    (q : ∀ i, Query K (PrefixSlots β ι i))
    (e : RowSlots β ι xs.length ≃ Fin w) (j : ℕ) :
    holds id (rename (fun t => e (.inl t)) (q xs.length)) (orderedRow xs b p e j) ↔
      orderedOpen b p q xs := by
  rw [holds_rename,orderedOpen]
  have h : orderedRow xs b p e j ∘ (fun t => e (.inl t)) =
      algebraMap K (AlgebraicClosure K) ∘ orderedBase xs b p := by
    funext i
    simp [orderedRow,flatRow]
  rw [h]

theorem orderedNext (xs : List ℕ) (b : β → K) (p : ℕ → ι → K)
    (q : ∀ i, Query K (PrefixSlots β ι i))
    (e : RowSlots β ι xs.length ≃ Fin w) (j : ℕ) :
    holds id (rename (insertHead e) (q (xs.length+1))) (orderedRow xs b p e j) ↔
      orderedOpen b p q (j :: xs) := by
  rw [holds_rename,orderedOpen]
  have h : orderedRow xs b p e j ∘ insertHead e =
      algebraMap K (AlgebraicClosure K) ∘ orderedBase (j :: xs) b p := by
    funext i
    cases i with
    | inl z => simp [orderedRow,flatRow,insertHead,orderedBase]
    | inr v =>
      obtain ⟨k,z⟩ := v
      refine Fin.cases ?_ (fun i => ?_) k <;>
        simp [orderedRow,flatRow,insertHead,orderedBase] <;> rfl
  rw [h] <;> rfl

#print axioms orderedPrior
#print axioms orderedNext
end Q473Plus.Effect.FiniteProof.Project19
