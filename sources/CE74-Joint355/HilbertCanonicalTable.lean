import HilbertEvaluationList
import HilbertGreedyIndependent
import HilbertGreedySpan
import HilbertGreedyExpansion
import HilbertTableTotal

namespace Q473Plus.Effect.Payload.HilbertBoundedCode.EvaluationList
variable {L I : Type} [Field L] {arity : I → Type} {n r : ℕ} (E : EvaluationList L I arity n r)

noncomputable def table : Table L I arity n r where
  component := E.component
  width := E.width
  eval := E.eval
  source := E.source
  entry := E.entry
  basis := E.pivots
  independent := fun j S => greedy_independent (L := L) (E.column j S) (E.pivots j S)
    (fun i hi => (E.pivot_iff j S i).mp hi)

theorem unique_read (S : ∀ i, Set (arity i → Fin r → L)) : ∃! x, E.table.reads S x := by
  apply E.table.total S
  intro j
  let C := S (E.component j)
  let B := E.pivots j C
  have h := greedy_span (L := L) (E.column j C) B (fun i => (E.pivot_iff j C i).mpr) (E.source j)
  obtain ⟨a,ha⟩ := greedy_expansion (fun k : ↥B => E.column j C k.val) (E.column j C (E.source j)) h
  exact ⟨a, fun v hv => ha ⟨v,hv⟩⟩

theorem pivot_flag {S : ∀ i, Set (arity i → Fin r → L)} {x : Fin n → L}
    (h : E.table.reads S x) (j : Fin n) (hj : E.entry j = none) :
    x j = if E.source j ∈ E.pivots j (S (E.component j)) then 1 else 0 := by
  have a := h j
  dsimp only [table] at a
  rw [hj] at a
  exact a

#print axioms unique_read
#print axioms pivot_flag
end Q473Plus.Effect.Payload.HilbertBoundedCode.EvaluationList
