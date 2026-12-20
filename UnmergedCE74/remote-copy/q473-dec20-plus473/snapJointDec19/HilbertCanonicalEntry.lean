import HilbertCanonicalTable

namespace Q473Plus.Effect.Payload.HilbertBoundedCode.EvaluationList
variable {L I : Type} [Field L] {arity : I → Type} {n r : ℕ} (E : EvaluationList L I arity n r)

theorem read_coefficient {S : ∀ i, Set (arity i → Fin r → L)} {x : Fin n → L}
    (h : E.table.reads S x) (j : Fin n) (k : Fin (E.width j)) (hj : E.entry j = some k)
    (a : ↥(E.pivots j (S (E.component j))) → L)
    (ha : ∀ v ∈ S (E.component j), E.eval j (E.source j) v =
      ∑ l : ↥(E.pivots j (S (E.component j))), a l * E.eval j l.val v) :
    x j = if hk : k ∈ E.pivots j (S (E.component j)) then a ⟨k,hk⟩ else 0 := by
  have g := h j
  dsimp only [table] at g
  rw [hj] at g
  obtain ⟨b,hb,hx⟩ := g
  have he := coefficient_unique (S (E.component j))
    (fun l : ↥(E.pivots j (S (E.component j))) => E.eval j l.val)
    (E.eval j (E.source j)) (E.table.independent j _) b a hb ha
  subst b
  exact hx

#print axioms read_coefficient
end Q473Plus.Effect.Payload.HilbertBoundedCode.EvaluationList
