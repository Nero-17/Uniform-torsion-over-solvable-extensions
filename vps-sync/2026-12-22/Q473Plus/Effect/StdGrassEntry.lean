import Q473Plus.Effect.StdHilbertEquation

namespace Q473Plus.Effect.Atlas.Query

def grassEntry {a : ℕ} (i : Fin a) (next : Fin a → Bool) :
    List (ℚ × ((Fin a × Fin a) → ℕ)) :=
  ((if next i then 1 else 0), fun _ => 0) ::
    List.ofFn (fun j : Fin a =>
      ((if next j then -1 else 0), fun k => if k = (i,j) then 1 else 0))

private theorem grassEntry_sum {Ω : Type} [Field Ω] {a : ℕ} (f : Fin a → Ω) :
    (List.ofFn f).sum = ∑ j, f j := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih _)

theorem grassEntry_spec {Ω : Type} [Field Ω] [CharZero Ω] {a : ℕ}
    (i : Fin a) (next : Fin a → Bool) (x : Fin a × Fin a → Ω) :
    ((grassEntry i next).map fun t => (t.1 : Ω) * ∏ j, x j ^ t.2 j).sum =
      (if next i then 1 else 0) - ∑ j : Fin a, if next j then x (i,j) else 0 := by
  have mono (j : Fin a) :
      (∏ k, x k ^ (if k = (i,j) then 1 else 0 : ℕ)) = x (i,j) := by
    rw [Finset.prod_eq_single (i,j)]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  rw [grassEntry, List.map_cons, List.sum_cons, List.map_ofFn, grassEntry_sum,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  apply congrArg₂ (· + ·)
  · cases hi : next i <;> simp [hi]
  · apply Finset.sum_congr rfl
    intro j _
    simp only [Function.comp_apply, mono]
    cases hj : next j <;> simp [hj]

end Q473Plus.Effect.Atlas.Query

