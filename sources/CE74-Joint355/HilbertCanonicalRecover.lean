import HilbertCanonicalTable
import HilbertMatrixReadback
namespace Q473Plus.Effect.Payload.HilbertBoundedCode.EvaluationList
variable {L I : Type} [Field L] {arity : I → Type} {n r : ℕ} (E : EvaluationList L I arity n r)

theorem recover (j : Fin n) (S : Set (arity (E.component j) → Fin r → L))
    (cut : ∀ x, x ∉ S → ∃ c : Fin (E.width j) → L,
      (∀ y ∈ S, ∑ i, c i * E.eval j i y = 0) ∧ ∑ i, c i * E.eval j i x ≠ 0) :
    ∃ a : Fin (E.width j) → ↥(E.pivots j S) → L,
      {x | ∀ i, E.eval j i x = ∑ k : ↥(E.pivots j S), a i k * E.eval j k.val x} = S := by
  let B := E.pivots j S
  have expand (i : Fin (E.width j)) : ∃ a : ↥B → L, ∀ x ∈ S,
      E.eval j i x = ∑ k : ↥B, a k * E.eval j k.val x := by
    have h := greedy_span (L := L) (E.column j S) B (fun k => (E.pivot_iff j S k).mpr) i
    obtain ⟨a,ha⟩ := greedy_expansion (fun k : ↥B => E.column j S k.val) (E.column j S i) h
    exact ⟨a, fun v hv => ha ⟨v,hv⟩⟩
  choose a ha using expand
  exact ⟨a, matrix_readback S (E.eval j) (fun k : ↥B => E.eval j k.val) a
    (E.table.independent j S) ha cut⟩

#print axioms recover
end Q473Plus.Effect.Payload.HilbertBoundedCode.EvaluationList
