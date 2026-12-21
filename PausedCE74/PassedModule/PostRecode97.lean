import SearchPost
namespace Q473Plus.Effect.FiniteProof
open Machine
variable {α : Type} [DecidableEq α]
    {p q : ℕ → Option (α × List (Strata α))} (r : ℕ → ℕ)
    (transfer : ∀ j out, p j = some out → q (r j) = some out)

def recodePost97 (p : ℕ → Option (α × List (Strata α))) (r : ℕ → ℕ) (t : List ℕ) :=
  (t.filter (fun j => (p j).isSome)).map r

include transfer in
theorem postRecode97 (t : List ℕ) (s : List (α × ℕ)) :
    post q (recodePost97 p r t) s = post p t s := by
  unfold recodePost97
  induction t generalizing s with
  | nil => rfl
  | cons j t ih =>
    cases h : p j with
    | none => simp [h,post,postStep,ih]
    | some out =>
      have h' := transfer j out h
      simp only [List.filter_cons,h,Option.isSome_some,if_true,List.map_cons,post]
      rw [ih]
      simp only [postStep,h,h']

include transfer in
theorem canPostRecode97 (x : α) (h : CanPost p x) : CanPost q x := by
  intro s
  obtain ⟨t,hit⟩ := h s
  refine ⟨recodePost97 p r t,?_⟩
  rw [postRecode97 r transfer]
  exact hit

include transfer in
theorem ticketRecode97 (x : α) (h : CanPost p x) :
    (x,postBound p x h) ∈ post q (recodePost97 p r (postTicket p x h).val) [] := by
  rw [postRecode97 r transfer]
  exact value_mem x _ (postTicket p x h).property

#print axioms ticketRecode97
end Q473Plus.Effect.FiniteProof
