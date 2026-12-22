import Q473Plus.Effect.Search

namespace Q473Plus.Effect.FiniteProof

variable {α : Type} [DecidableEq α]

/-- The local verifier computes the parent output from the listed child
outputs, rejecting malformed codes before any restricted-domain call. -/
structure Rule (α : Type) where
  premises : List (α × ℕ)
  result : α × ℕ

variable (read : ℕ → Option (Rule α))

def step (i : ℕ) (seen : List (α × ℕ)) : List (α × ℕ) :=
  match read i with
  | none => seen
  | some r => if ∀ p ∈ r.premises, p ∈ seen then r.result :: seen else seen

def run : List ℕ → List (α × ℕ)
  | [] => []
  | i :: t => step read i (run t)

inductive Derives : α × ℕ → Prop where
  | node (i : ℕ) (r : Rule α) (ok : read i = some r)
      (children : ∀ p ∈ r.premises, Derives p) : Derives r.result

theorem step_mono (i : ℕ) {s t : List (α × ℕ)} (h : s ⊆ t) :
    step read i s ⊆ step read i t := by
  unfold step
  cases read i with
  | none => exact h
  | some r =>
    simp only
    split
    · rename_i hs
      rw [if_pos (fun p hp => h (hs p hp))]
      exact List.cons_subset_cons _ h
    · split
      · exact fun _ hp => List.mem_cons_of_mem _ (h hp)
      · exact h

theorem merge (s t : List ℕ) :
    run read s ⊆ run read (s ++ t) ∧ run read t ⊆ run read (s ++ t) := by
  induction s with
  | nil => simp [run]
  | cons i s ih =>
    rw [List.cons_append,run,run]
    refine ⟨step_mono read i ih.1,?_⟩
    unfold step
    cases read i with
    | none => exact ih.2
    | some r =>
      simp only
      split
      · exact fun _ hp => List.mem_cons_of_mem _ (ih.2 hp)
      · exact ih.2

theorem compile (p : α × ℕ) (h : Derives read p) :
    ∃ t, p ∈ run read t := by
  induction h with
  | node i r ok children ih =>
    have gather (l : List (α × ℕ)) (hl : l ⊆ r.premises) : ∃ t, l ⊆ run read t := by
      induction l with
      | nil => exact ⟨[],by simp⟩
      | cons p l recH =>
        obtain ⟨u,hu⟩ := ih p (hl (by simp))
        obtain ⟨v,hv⟩ := recH (fun _ hp => hl (List.mem_cons_of_mem _ hp))
        refine ⟨u ++ v,?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hm
        · exact (merge read u v).1 hu
        · exact (merge read u v).2 (hv hm)
    obtain ⟨t,ht⟩ := gather r.premises (fun _ hp => hp)
    refine ⟨i :: t,?_⟩
    simp only [run,step,ok]
    rw [if_pos (fun _ hp => ht hp)]
    exact List.mem_cons_self

theorem valid (t : List ℕ) : ∀ p ∈ run read t, Derives read p := by
  induction t with
  | nil => simp [run]
  | cons i t ih =>
    rw [run,step]
    cases h : read i with
    | none => exact ih
    | some r =>
      simp only
      split
      · rename_i hp
        intro p hm
        rcases List.mem_cons.mp hm with rfl | hl
        · exact .node i r h (fun q hq => ih q (hp q hq))
        · exact ih _ hl
      · exact ih

def decodePair (i : ℕ) : Option (ℕ × List ℕ) :=
  Encodable.decode (α := ℕ × List ℕ) i

def decode (i : ℕ) : ℕ × List ℕ :=
  (decodePair i).getD (0,[])

def bound (a : α) (h : ∃ n, Derives read (a,n)) : {n // Derives read (a,n)} :=
  let c := certificate decode (by
    intro p
    exact ⟨Encodable.encode (α := ℕ × List ℕ) p,by unfold decode; unfold decodePair; rw [Encodable.encodek]; rfl⟩)
    (fun p => decide ((a,p.1) ∈ run read p.2)) (by
      obtain ⟨n,hn⟩ := h
      obtain ⟨t,ht⟩ := compile read _ hn
      exact ⟨(n,t),decide_eq_true ht⟩)
  ⟨c.val.1,valid read c.val.2 _ (of_decide_eq_true c.property)⟩

theorem correct (occurs : α → ℕ → Prop)
    (sound : ∀ i r, read i = some r →
      (∀ p ∈ r.premises, ∀ k, occurs p.1 k → k ≤ p.2) →
      ∀ k, occurs r.result.1 k → k ≤ r.result.2)
    (a : α) (h : ∃ n, Derives read (a,n)) (k : ℕ) (hk : occurs a k) :
    k ≤ (bound read a h).val := by
  have aux (p : α × ℕ) (hp : Derives read p) : ∀ j, occurs p.1 j → j ≤ p.2 := by
    induction hp with
    | node i r ok _ ih => exact sound i r ok ih
  exact aux _ (bound read a h).property k hk

#print axioms correct
end Q473Plus.Effect.FiniteProof
