import Q473Plus.Effect.StdHilbertEquation

namespace Q473Plus.Effect.Atlas.Query

def grassReindex {a b p : ℕ}
    (e : (Fin a × Fin a) ⊕ (Fin b × Fin b) ≃ Fin p)
    (ts : List (ℤ × ((Fin a × Fin a) → ℕ))) : List (ℤ × (Fin p → ℕ)) :=
  ts.map fun t => (t.1, fun j => Sum.elim t.2 (fun _ => 0) (e.symm j))

theorem grassReindex_spec {Ω : Type} [Field Ω] {a b p : ℕ}
    (e : (Fin a × Fin a) ⊕ (Fin b × Fin b) ≃ Fin p)
    (ts : List (ℤ × ((Fin a × Fin a) → ℕ))) (x : Fin p → Ω) :
    ((grassReindex e ts).map fun t => (t.1 : Ω) * ∏ j, x j ^ t.2 j).sum =
      (ts.map fun t => (t.1 : Ω) * ∏ j, x (e (.inl j)) ^ t.2 j).sum := by
  have prod (m : Fin a × Fin a → ℕ) :
      (∏ j, x j ^ Sum.elim m (fun _ => 0) (e.symm j)) =
        ∏ j, x (e (.inl j)) ^ m j := by
    rw [← e.prod_comp (fun j => x j ^ Sum.elim m (fun _ => 0) (e.symm j)),
      Fintype.prod_sum_type]
    simp
  simp only [grassReindex, List.map_map, Function.comp_def, prod]

end Q473Plus.Effect.Atlas.Query

