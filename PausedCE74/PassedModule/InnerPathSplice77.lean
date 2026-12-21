import InnerPathPostAppend75

namespace Q473Plus.Effect.FiniteProof
open Machine
variable {α : Type} [DecidableEq α]
    {p q : ℕ → Option (α × List (Strata α))}

theorem postStack77 (parse : ℕ → Option (α × List (Strata α))) (t : List ℕ)
    (s : List (α × ℕ)) : ∃ newRows, post parse t s = newRows ++ s := by
  induction t generalizing s with
  | nil => exact ⟨[],rfl⟩
  | cons j t ih =>
    obtain ⟨l,h⟩ := ih (postStep parse j s)
    rw [post,h]
    unfold postStep
    cases parse j with
    | none => exact ⟨l,rfl⟩
    | some pair =>
      obtain ⟨x,ps⟩ := pair
      simp only
      split
      · exact ⟨l ++ [(x,maximum (fun y => value y s) ps)],by simp⟩
      · exact ⟨l,rfl⟩

theorem postFlatten77 (parse : ℕ → Option (α × List (Strata α)))
    (tickets : List (List ℕ)) (s : List (α × ℕ)) :
    ∀ t ∈ tickets, (post parse t []).map Prod.fst ⊆
      (post parse tickets.flatten s).map Prod.fst := by
  induction tickets generalizing s with
  | nil => simp
  | cons u us ih =>
    intro t ht
    rw [List.flatten_cons,post_append]
    rcases List.mem_cons.mp ht with he | hm
    · subst t
      have sub : (post parse u []).map Prod.fst ⊆ (post parse u s).map Prod.fst :=
        postAppend75 (p := parse) (q := parse) (fun _ _ h => h) u [] s (by simp)
      intro x hx
      exact post_preserves parse us.flatten (post parse u s) (sub hx)
    · exact ih (post parse u s) t hm

theorem postSplice77 (transfer : ∀ i out, p i = some out → q i = some out)
    (old : List ℕ) (tickets : List (List ℕ)) :
    let replay := old.filter (fun j => (p j).isSome) ++ tickets.flatten
    (∃ newRows, post q replay [] = newRows ++ post p old []) ∧
    (∀ t ∈ tickets, (post q t []).map Prod.fst ⊆ (post q replay []).map Prod.fst) := by
  intro replay
  unfold replay
  rw [post_append,exactPostAppend75 transfer]
  exact ⟨postStack77 q tickets.flatten (post p old []),postFlatten77 q tickets (post p old [])⟩

theorem postOldRow77 (transfer : ∀ i out, p i = some out → q i = some out)
    (old : List ℕ) (tickets : List (List ℕ)) (row : α × ℕ)
    (hit : row ∈ post p old []) :
    row ∈ post q (old.filter (fun j => (p j).isSome) ++ tickets.flatten) [] := by
  obtain ⟨newRows,h⟩ := (postSplice77 transfer old tickets).1
  rw [h]
  exact List.mem_append.mpr (Or.inr hit)

#print axioms postSplice77
#print axioms postOldRow77
end Q473Plus.Effect.FiniteProof
