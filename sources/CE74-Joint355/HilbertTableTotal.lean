import HilbertNormalTable

namespace Q473Plus.Effect.Payload.HilbertBoundedCode.Table
variable {L I : Type} [Field L] {arity : I → Type} {n r : ℕ}
variable (T : Table L I arity n r)

theorem total (S : ∀ i, Set (arity i → Fin r → L))
    (expand : ∀ j, let C := S (T.component j)
                   let B := T.basis j C
                   ∃ a : ↥B → L, ∀ v ∈ C, T.eval j (T.source j) v =
                     ∑ l : ↥B, a l * T.eval j l.val v) :
    ∃! x, T.reads S x := by
  dsimp only at expand
  choose a ha using expand
  let x : Fin n → L := fun j =>
    match T.entry j with
    | none => if T.source j ∈ T.basis j (S (T.component j)) then 1 else 0
    | some k => if hk : k ∈ T.basis j (S (T.component j)) then a j ⟨k, hk⟩ else 0
  have hx : T.reads S x := by
    intro j
    dsimp only [x]
    cases e : T.entry j with
    | none => rfl
    | some k => exact ⟨a j, ha j, rfl⟩
  exact ⟨x, hx, fun _ hy => T.functional hy hx⟩

#print axioms total
end Q473Plus.Effect.Payload.HilbertBoundedCode.Table
