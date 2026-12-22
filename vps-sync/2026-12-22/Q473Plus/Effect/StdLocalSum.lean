import Mathlib

namespace Q473Plus.Effect.Atlas.Query

theorem std_local_sum {R : Type} [CommRing R] {m n : ℕ}
    (g : Fin m → R) (h : Fin n → R) :
    Ideal.span (Set.range fun i => Sum.elim g h (finSumFinEquiv.symm i)) =
      Ideal.span (Set.range g) ⊔ Ideal.span (Set.range h) := by
  have e : (Set.range fun i => Sum.elim g h (finSumFinEquiv.symm i)) =
      Set.range g ∪ Set.range h := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      dsimp only
      cases (finSumFinEquiv.symm i : Fin m ⊕ Fin n) with
      | inl j => exact Or.inl ⟨j,rfl⟩
      | inr j => exact Or.inr ⟨j,rfl⟩
    · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
      · exact ⟨finSumFinEquiv (Sum.inl i),by simp⟩
      · exact ⟨finSumFinEquiv (Sum.inr j),by simp⟩
  rw [e,Ideal.span_union]

end Q473Plus.Effect.Atlas.Query


