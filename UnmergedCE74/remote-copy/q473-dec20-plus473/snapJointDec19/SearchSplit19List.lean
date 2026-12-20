import SearchCode

namespace Q473Plus.Effect.FiniteProof
open Machine
variable {α : Type}

theorem split19_partition {X : Type*} (s : Finset X) (P Q : X → Prop)
    {occ : α → ℕ → Prop} {l r : α}
    (cover : ∀ x ∈ s, P x ∨ Q x)
    (left : ∀ t : Finset X, t.Nonempty → t ⊆ s → (∀ x ∈ t, P x) → occ l t.card)
    (right : ∀ t : Finset X, t.Nonempty → t ⊆ s → (∀ x ∈ t, Q x) → occ r t.card) :
    sampleCheck occ s.card (.split l r) := by
  classical
  refine ⟨(s.filter P).card, (s.filter (fun x => ¬ P x)).card, ?_, ?_, ?_⟩
  · by_cases h : (s.filter P).Nonempty
    · exact Or.inr (left _ h (Finset.filter_subset _ _) fun x hx =>
        (Finset.mem_filter.mp hx).2)
    · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h))
  · by_cases h : (s.filter (fun x => ¬ P x)).Nonempty
    · refine Or.inr (right _ h (Finset.filter_subset _ _) ?_)
      intro x hx
      obtain ⟨hs, hn⟩ := Finset.mem_filter.mp hx
      exact (cover x hs).resolve_left hn
    · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h))
  · rw [Finset.card_filter_add_card_filter_not]

def split19Labels (label : List α → α) (test : α → α → α → Bool) : List α → Bool
  | [] => true
  | a :: tail => test (label (a :: tail)) a (label tail) && split19Labels label test tail

theorem split19Labels_spec (label : List α → α) (test : α → α → α → Bool)
    (xs : List α) :
    split19Labels label test xs = true ↔
      ∀ (pre : List α) (a : α) (tail : List α), xs = pre ++ a :: tail →
        test (label (a :: tail)) a (label tail) = true := by
  induction xs with
  | nil =>
    constructor
    · intro _ pre a tail h
      cases pre <;> simp at h
    · intro _; rfl
  | cons b xs ih =>
    rw [split19Labels, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨first,rest⟩ pre a tail h
      cases pre with
      | nil =>
        change b :: xs = a :: tail at h
        cases h
        exact first
      | cons c pre => exact rest pre a tail (List.cons.inj h).2
    · intro h
      exact ⟨h [] b xs rfl,fun pre a tail eq => h (b :: pre) a tail (by simp [eq])⟩

theorem split19Emit [Encodable α] [DecidableEq α]
    (verify : α → Instruction α → ℕ → Bool) (label : List α → α)
    (ticket : α → α → α → ℕ) (xs : List α)
    (ok : split19Labels label (fun p a b => verify p (.split a b) (ticket p a b)) xs = true)
    (leaves : ∀ a ∈ xs, ∃ n, Derives (readPlans (parseCode verify)) (a,n))
    (empty : ∃ n, Derives (readPlans (parseCode verify)) (label [],n)) :
    ∃ n, Derives (readPlans (parseCode verify)) (label xs,n) := by
  induction xs with
  | nil => exact empty
  | cons a xs ih =>
    rw [split19Labels,Bool.and_eq_true] at ok
    have rest := ih ok.2 (fun y hy => leaves y (List.mem_cons_of_mem _ hy))
    apply emit_code verify _ (.split a (label xs)) (ticket (label (a :: xs)) a (label xs)) ok.1
    intro y hy
    simp [plans,support] at hy
    rcases hy with rfl | rfl
    · exact leaves _ List.mem_cons_self
    · exact rest

#print axioms split19Emit
#print axioms split19Labels_spec
#print axioms split19_partition
end Q473Plus.Effect.FiniteProof
