import HilbertGeneratedReadback
namespace Q473Plus.Effect.Payload.HilbertBoundedCode.EvaluationList
variable {L I : Type} [Field L] {arity : I → Type} {n r : ℕ} (E : EvaluationList L I arity n r)

theorem read_recovered_entry {S : ∀ i, Set (arity i → Fin r → L)} {x : Fin n → L}
    (hx : E.table.reads S x) (j : Fin n)
    (a : Fin (E.width j) → ↥(E.pivots j (S (E.component j))) → L)
    (ha : {v | ∀ i, E.eval j i v =
        ∑ k : ↥(E.pivots j (S (E.component j))), a i k * E.eval j k.val v} =
        S (E.component j)) (k : Fin (E.width j)) (hk : E.entry j = some k) :
    x j = if h : k ∈ E.pivots j (S (E.component j)) then a (E.source j) ⟨k,h⟩ else 0 := by
  apply E.read_coefficient hx j k hk (a (E.source j))
  intro v hv
  rw [← ha] at hv
  exact hv (E.source j)

#print axioms read_recovered_entry
end Q473Plus.Effect.Payload.HilbertBoundedCode.EvaluationList
