import Q473Plus.Effect.OrbitQuery

namespace Q473Plus.Effect.Atlas.Query
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {n : ℕ}

private def chartFalse (one : R) : Query R I :=
  .atom (.conj (.zero (.coeff one)) (.neg (.zero (.coeff one))))

private theorem chartFalse_spec (c : R → k) (one : R) (x : I → Ω) :
    ¬ holds c (chartFalse one) x := by
  simp [chartFalse, holds, Test.holds]

def chartAll (one : R) : {n : ℕ} → (Fin n → Query R I) → Query R I
  | 0, _ => .imp (chartFalse one) (chartFalse one)
  | n + 1, f => .both (f 0) (chartAll one (n := n) (fun i => f i.succ))

def chartAny (one : R) (f : Fin n → Query R I) : Query R I :=
  .imp (chartAll one (fun i => .imp (f i) (chartFalse one))) (chartFalse one)

theorem chartAll_spec (c : R → k) (one : R) (f : Fin n → Query R I) (x : I → Ω) :
    holds c (chartAll one f) x ↔ ∀ i, holds c (f i) x := by
  induction n with
  | zero => simp [chartAll, holds]
  | succ n ih =>
    rw [chartAll, holds, ih, Fin.forall_fin_succ]

theorem chartAny_spec (c : R → k) (one : R) (f : Fin n → Query R I) (x : I → Ω) :
    holds c (chartAny one f) x ↔ ∃ i, holds c (f i) x := by
  rw [chartAny, holds, chartAll_spec]
  constructor
  · intro h
    by_contra hn
    apply chartFalse_spec c one x
    apply h
    intro i
    rw [holds]
    exact fun hi => (hn ⟨i, hi⟩).elim
  · rintro ⟨i, hi⟩ h
    have hh := h i
    rw [holds] at hh
    exact hh hi

end Q473Plus.Effect.Atlas.Query

