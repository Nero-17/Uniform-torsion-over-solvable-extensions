import SearchPost

namespace Q473Plus.Effect.FiniteProof
open Machine
variable {α : Type} [DecidableEq α]
    (parse : ℕ → Option (α × List (Strata α)))

theorem post_labels_mono (t : List ℕ) (s r : List (α × ℕ))
    (h : s.map Prod.fst ⊆ r.map Prod.fst) :
    (post parse t s).map Prod.fst ⊆ (post parse t r).map Prod.fst := by
  induction t generalizing s r with
  | nil => exact h
  | cons j t ih =>
    apply ih (postStep parse j s) (postStep parse j r)
    unfold postStep
    cases parse j with
    | none => exact h
    | some q =>
      obtain ⟨x,ps⟩ := q
      simp only
      split
      · rename_i hs
        rw [ite_eq_left (fun y hy => h (hs y hy))]
        simp only [List.map_cons]
        intro y hy
        exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (fun e => h e))
      · split
        · exact fun _ hy => List.mem_cons_of_mem _ (h hy)
        · exact h

theorem post_batch_uniform (l : List α) (h : ∀ x ∈ l, CanPost parse x) :
    ∃ t, ∀ s, l ⊆ (post parse t s).map Prod.fst := by
  induction l with
  | nil => exact ⟨[], fun _ => by simp⟩
  | cons x l ih =>
    obtain ⟨u,hu⟩ := h x List.mem_cons_self []
    obtain ⟨v,hv⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨u ++ v, fun s => ?_⟩
    rw [post_append]
    intro y hy
    rcases List.mem_cons.mp hy with rfl | e
    · exact post_preserves parse v _ (post_labels_mono parse u [] s (by simp) hu)
    · exact hv _ e

def postBatchTicket (l : List α) (h : ∀ x ∈ l, CanPost parse x) (s : List (α × ℕ)) :
    {t : List ℕ // ∀ x ∈ l, x ∈ (post parse t s).map Prod.fst} :=
  let ticket := certificate (fun i => (Encodable.decode (α := List ℕ) i).getD [])
    (by
      intro t
      refine ⟨Encodable.encode t,?_⟩
      change (Encodable.decode (α := List ℕ) (Encodable.encode t)).getD [] = t
      rw [Encodable.encodek]
      rfl)
    (fun t => decide (∀ x ∈ l, x ∈ (post parse t s).map Prod.fst))
    (by
      obtain ⟨t,ht⟩ := post_batch_uniform parse l h
      exact ⟨t,decide_eq_true (fun _ hx => ht s hx)⟩)
  ⟨ticket.val,of_decide_eq_true ticket.property⟩

theorem postBatchTicket_uniform (l : List α) (h : ∀ x ∈ l, CanPost parse x)
    (s : List (α × ℕ)) :
    l ⊆ (post parse (postBatchTicket parse l h []).val s).map Prod.fst := by
  intro x hx
  exact post_labels_mono parse _ [] s (by simp) ((postBatchTicket parse l h []).property x hx)

#print axioms postBatchTicket_uniform
end Q473Plus.Effect.FiniteProof
