import Q473Plus.Effect.SpanNormalized
import Q473Plus.Effect.MarkedFamily
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r m n p l s b : ℕ}

def polarizedFamily (one : R) (d : ℕ) (power : ℕ → R)
    (e : Fin (m+m) × Fin r × Fin r ≃ Fin n) (mark : Fin (m+m) → Fin r → Fin p)
    (origin : Fin r → Fin p) (variety : Query R (Fin p ⊕ Fin 1 × Fin r))
    (graph : Query R (Fin p ⊕ Fin 3 × Fin r))
    (a : Fin l → Formula (R ⊕ Fin p) (Fin r))
    (g : Fin s → Formula (R ⊕ (Fin b ⊕ Fin p)) (Fin r))
    (divisorChart : Query R (Fin b ⊕ Fin p)) : Query R (Fin p) :=
  .both (markedFamily one d power e mark origin variety graph)
    (.both (spanTest one a) (.some b (.both divisorChart
      (.both (fixedSymmetry one Sum.inr (Sum.inr ∘ origin) variety graph g)
        (hyperplaneQuery one (fun i => extendParams (Fin b) (a i)) g (2 * level d))))))

theorem polarizedFamily_spec (c : R → k) (one : R) (d : ℕ) (power : ℕ → R)
    (e : Fin (m+m) × Fin r × Fin r ≃ Fin n) (mark : Fin (m+m) → Fin r → Fin p)
    (origin : Fin r → Fin p) (variety : Query R (Fin p ⊕ Fin 1 × Fin r))
    (graph : Query R (Fin p ⊕ Fin 3 × Fin r))
    (a : Fin l → Formula (R ⊕ Fin p) (Fin r))
    (g : Fin s → Formula (R ⊕ (Fin b ⊕ Fin p)) (Fin r))
    (divisorChart : Query R (Fin b ⊕ Fin p)) (x : Fin p → Ω) :
    holds c (polarizedFamily one d power e mark origin variety graph a g divisorChart) x ↔
      holds c (markedFamily one d power e mark origin variety graph) x ∧
      holds c (spanTest one a) x ∧ ∃ u : Fin b → Ω, holds c divisorChart (Sum.elim u x) ∧
        holds c (fixedSymmetry one Sum.inr (Sum.inr ∘ origin) variety graph g) (Sum.elim u x) ∧
        holds c (hyperplaneQuery one (fun i => extendParams (Fin b) (a i)) g (2 * level d))
          (Sum.elim u x) := by
  simp only [polarizedFamily,holds]
end Q473Plus.Effect.Atlas.Query
