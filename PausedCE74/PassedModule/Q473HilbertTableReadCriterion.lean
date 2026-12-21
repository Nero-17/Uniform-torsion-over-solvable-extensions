import Q473HilbertTableExistence

namespace Q473Plus.Effect.Payload.HilbertBoundedCode

theorem Table.unique_reads_iff_span473 {L I : Type} [Field L] {arity : I → Type} {n r : ℕ}
    (T : Table L I arity n r) (S : ∀ i, Set (arity i → Fin r → L)) :
    (∃! x, T.reads S x) ↔
      ∀ j, T.entry j ≠ none →
        let C := S (T.component j)
        let B := T.basis j C
        (fun x : C => T.eval j (T.source j) x.val) ∈
          Submodule.span L (Set.range (fun l : ↥B => fun x : C => T.eval j l.val x.val)) := by
  constructor
  · rintro ⟨x, hx, _⟩ j hj
    have hr := hx j
    dsimp only at hr
    cases he : T.entry j with
    | none => exact (hj he).elim
    | some k =>
      rw [he] at hr
      obtain ⟨a, ha, _⟩ := hr
      exact (pivot_span_coefficients473 (S (T.component j))
        (fun l : ↥(T.basis j (S (T.component j))) => T.eval j l.val)
        (T.eval j (T.source j))).mpr ⟨a, ha⟩
  · exact T.unique_reads_of_span473 S

end Q473Plus.Effect.Payload.HilbertBoundedCode
