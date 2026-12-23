import Mathlib

namespace Q473.CE74.Collision1395

theorem collision {C : ℕ} {Y A X : Type} [Fintype Y]
    (bound : Fintype.card Y ≤ C) (point : Fin (C + 1) → Y)
    (α : A ≃ X) (T : Fin (C + 1) → X ≃ X)
    (Iso : Fin (C + 1) → Fin (C + 1) → Type)
    (act : ∀ p q, Iso p q → X → X)
    (fine : ∀ p q, point p = point q → ∃ f : Iso p q,
      ∀ a, act p q f ((T p).symm (α a)) = (T q).symm (α a)) :
    ∃ p q, p ≠ q ∧ point p = point q ∧ ∃ f : Iso p q,
      ∀ x, act p q f x = (T q).symm (T p x) := by
  have large : Fintype.card Y < Fintype.card (Fin (C + 1)) := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le bound
  obtain ⟨p, q, hpq, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt point large
  obtain ⟨f, hf⟩ := fine p q eq
  refine ⟨p, q, hpq, eq, f, ?_⟩
  intro x
  simpa using hf (α.symm (T p x))

end Q473.CE74.Collision1395
