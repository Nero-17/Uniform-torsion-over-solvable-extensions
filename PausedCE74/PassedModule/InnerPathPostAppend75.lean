import SearchPost

namespace Q473Plus.Effect.FiniteProof
open Machine
variable {α : Type} [DecidableEq α]
    {p q : ℕ → Option (α × List (Strata α))}
    (transfer : ∀ i out, p i = some out → q i = some out)

include transfer in
theorem postStepAppend75 (j : ℕ) (s s' : List (α × ℕ))
    (hs : s.map Prod.fst ⊆ s'.map Prod.fst) :
    (postStep p j s).map Prod.fst ⊆ (postStep q j s').map Prod.fst := by
  have keep : s.map Prod.fst ⊆ (postStep q j s').map Prod.fst := by
    intro z hz
    exact post_preserves q [j] s' (hs hz)
  cases he : p j with
  | none => simpa only [postStep,he] using keep
  | some pair =>
    obtain ⟨x,ps⟩ := pair
    have he' := transfer j (x,ps) he
    by_cases hp : ∀ y ∈ ps.flatMap support, y ∈ s.map Prod.fst
    · have hp' : ∀ y ∈ ps.flatMap support, y ∈ s'.map Prod.fst :=
        fun y hy => hs (hp y hy)
      simp only [postStep,he,he',if_pos hp,if_pos hp',List.map_cons]
      exact List.cons_subset_cons _ hs
    · simpa only [postStep,he,if_neg hp] using keep

include transfer in
theorem postAppend75 (t : List ℕ) (s s' : List (α × ℕ))
    (hs : s.map Prod.fst ⊆ s'.map Prod.fst) :
    (post p t s).map Prod.fst ⊆ (post q t s').map Prod.fst := by
  induction t generalizing s s' with
  | nil => exact hs
  | cons j t ih => exact ih _ _ (postStepAppend75 transfer j s s' hs)

include transfer in
theorem canPostAppend75 (x : α) (can : CanPost p x) : CanPost q x := by
  intro s
  obtain ⟨t,hit⟩ := can s
  exact ⟨t,postAppend75 transfer t s s (fun _ h => h) hit⟩

include transfer in
theorem exactPostAppend75 (t : List ℕ) (s : List (α × ℕ)) :
    post q (t.filter (fun j => (p j).isSome)) s = post p t s := by
  induction t generalizing s with
  | nil => rfl
  | cons j t ih =>
    cases h : p j with
    | none => simp [h,post,postStep,ih]
    | some out =>
      have h' := transfer j out h
      simp only [List.filter_cons,h,Option.isSome_some,if_true,post]
      rw [ih]
      simp only [postStep,h,h']

include transfer in
theorem readPlansAppend75 [Encodable α] (i : ℕ) (r : Rule α)
    (h : readPlans p i = some r) : readPlans q i = some r := by
  unfold readPlans at h ⊢
  obtain ⟨⟨j,t⟩,hd,h⟩ := Option.bind_eq_some_iff.mp h
  refine Option.bind_eq_some_iff.mpr ⟨(j,t),hd,?_⟩
  obtain ⟨out,hp,ok⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨out,transfer j out hp,ok⟩

include transfer in
theorem derivesAppend75 [Encodable α] (x : α × ℕ)
    (h : Derives (readPlans p) x) : Derives (readPlans q) x := by
  induction h with
  | node i r ok _ ih => exact Derives.node i r (readPlansAppend75 transfer i r ok) ih

#print axioms canPostAppend75
#print axioms exactPostAppend75
#print axioms derivesAppend75
end Q473Plus.Effect.FiniteProof
