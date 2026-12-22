import Q473Plus.Effect.AbelianQuery
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r : ℕ}

def groupGraph (G : Query R (Fin 3 × Fin r)) :
    Query R (Fin r ⊕ Fin r ⊕ Fin r ⊕ Empty) :=
  rename (fun j => if j.1 = 0 then Sum.inl j.2 else if j.1 = 1 then Sum.inr (Sum.inl j.2)
    else Sum.inr (Sum.inr (Sum.inl j.2))) G

def groupSentence (one : R) (P : Query R (Fin r)) (G : Query R (Fin 3 × Fin r)) :
    Query R Empty := abelianQuery one (rename Sum.inl P) (groupGraph G)

theorem groupSentence_spec (one : R) (P : Query R (Fin r)) (G : Query R (Fin 3 × Fin r))
    (c : R → k) (S : Set (Fin r → Ω))
    (points : ∀ v, v ∈ S ↔ normalized v ∧ holds c P v)
    (op : S → S → S) (graph : ∀ a b d : S, holds c G (triple a.val b.val d.val) ↔ op a b = d) :
    holds c (groupSentence one P G) (Empty.elim : Empty → Ω) ↔
      (∀ a b, op a b = op b a) ∧ (∀ a b d, op (op a b) d = op a (op b d)) ∧
      ∃ e, ∀ a, op e a = a ∧ ∃ b, op a b = e := by
  have eq : S = normCarrier c (rename Sum.inl P) (Empty.elim : Empty → Ω) := by
    ext v
    rw [points]
    change _ ↔ holds c (rename Sum.inl P) (Sum.elim v (Empty.elim : Empty → Ω)) ∧ normalized v
    rw [holds_rename]
    exact and_comm
  subst S
  apply abelianQuery_spec one _ _ c _ op
  intro a b d
  rw [groupGraph,holds_rename]
  refine Iff.trans ?_ (graph a b d)
  apply iff_of_eq
  apply congrArg (holds c G)
  funext j
  rcases j with ⟨i,l⟩
  fin_cases i <;> rfl

theorem groupSentence_solver (one : R) (P : Query R (Fin r)) (G : Query R (Fin 3 × Fin r))
    (c : R → k) (S : Set (Fin r → Ω))
    (points : ∀ v, v ∈ S ↔ normalized v ∧ holds c P v)
    (op : S → S → S) (graph : ∀ a b d : S, holds c G (triple a.val b.val d.val) ↔ op a b = d)
    (solver : Query R Empty → Bool)
    (correct : ∀ q, solver q = true ↔ holds c q (Empty.elim : Empty → Ω)) :
    solver (groupSentence one P G) = true ↔
      (∀ a b, op a b = op b a) ∧ (∀ a b d, op (op a b) d = op a (op b d)) ∧
      ∃ e, ∀ a, op e a = a ∧ ∃ b, op a b = e := by
  rw [correct,groupSentence_spec one P G c S points op graph]
end Q473Plus.Effect.Atlas.Query
