import SearchCode

namespace Q473Plus.Effect.FiniteProof
open Machine
variable {α : Type} [DecidableEq α]

theorem value_mem (x : α) (s : List (α × ℕ)) (h : x ∈ s.map Prod.fst) :
    (x,value x s) ∈ s := by
  induction s with
  | nil => simp at h
  | cons q s ih =>
    obtain ⟨b,n⟩ := q
    by_cases e : x = b
    · subst x
      simp [value]
    · rw [value,ite_eq_right e]
      exact List.mem_cons_of_mem _ (ih ((List.mem_cons.mp h).resolve_left e))

variable (parse : ℕ → Option (α × List (Strata α)))

def postStep (j : ℕ) (s : List (α × ℕ)) : List (α × ℕ) :=
  match parse j with
  | none => s
  | some (x,ps) =>
    if ∀ y ∈ ps.flatMap support, y ∈ s.map Prod.fst then
      (x,maximum (fun y => value y s) ps) :: s
    else s

def post : List ℕ → List (α × ℕ) → List (α × ℕ)
  | [], s => s
  | j :: t, s => post t (postStep parse j s)

theorem post_append (u v : List ℕ) (s : List (α × ℕ)) :
    post parse (u ++ v) s = post parse v (post parse u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons j u ih => exact ih _

theorem post_preserves (t : List ℕ) (s : List (α × ℕ)) :
    s.map Prod.fst ⊆ (post parse t s).map Prod.fst := by
  induction t generalizing s with
  | nil => exact fun _ h => h
  | cons j t ih =>
    intro x h
    apply ih (postStep parse j s)
    unfold postStep
    cases parse j with
    | none => exact h
    | some q =>
      obtain ⟨y,ps⟩ := q
      simp only
      split
      · exact List.mem_cons_of_mem _ h
      · exact h

def CanPost (x : α) : Prop :=
  ∀ s, ∃ t, x ∈ (post parse t s).map Prod.fst

theorem post_join (x : α) (j : ℕ) (ps : List (Strata α)) (ok : parse j = some (x,ps))
    (child : ∀ y ∈ ps.flatMap support, CanPost parse y) : CanPost parse x := by
  have gather (l : List α) (hl : l ⊆ ps.flatMap support) (s : List (α × ℕ)) :
      ∃ t, l ⊆ (post parse t s).map Prod.fst := by
    induction l generalizing s with
    | nil => exact ⟨[],by simp⟩
    | cons y l ih =>
      obtain ⟨u,hu⟩ := child y (hl (by simp)) s
      obtain ⟨v,hv⟩ := ih (fun _ h => hl (List.mem_cons_of_mem _ h)) (post parse u s)
      refine ⟨u ++ v,?_⟩
      rw [post_append]
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · exact post_preserves parse v _ hu
      · exact hv h
  intro s
  obtain ⟨t,ht⟩ := gather (ps.flatMap support) (fun _ h => h) s
  refine ⟨t ++ [j],?_⟩
  rw [post_append]
  simp only [post,postStep,ok]
  rw [ite_eq_left (fun _ h => ht h)]
  exact List.mem_cons_self

def postTicket (x : α) (h : CanPost parse x) :
    {l : List ℕ // x ∈ (post parse l []).map Prod.fst} :=
  let t := certificate (fun i => (Encodable.decode (α := List ℕ) i).getD [])
    (by
      intro l
      refine ⟨Encodable.encode l,?_⟩
      change (Encodable.decode (α := List ℕ) (Encodable.encode l)).getD [] = l
      rw [Encodable.encodek]
      rfl)
    (fun l => decide (x ∈ (post parse l []).map Prod.fst))
    (by obtain ⟨l,hl⟩ := h []; exact ⟨l,decide_eq_true hl⟩)
  ⟨t.val,of_decide_eq_true t.property⟩

def postBound (x : α) (h : CanPost parse x) : ℕ :=
  value x (post parse (postTicket parse x h).val [])

#print axioms post_join
end Q473Plus.Effect.FiniteProof
