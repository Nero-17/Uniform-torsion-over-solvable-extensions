import Q473Plus.Effect.OrbitQuery
namespace Q473Plus.Effect.Atlas.Query
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p n : ℕ}

def binary (a : Query R (Fin p ⊕ Fin n)) (i : Fin p → I) (j : Fin n → I) :=
  rename (Sum.elim i j) a

theorem holds_binary (c : R → k) (a : Query R (Fin p ⊕ Fin n)) (i : Fin p → I)
    (j : Fin n → I) (x : I → Ω) :
    holds c (binary a i j) x ↔ holds c a (Sum.elim (x ∘ i) (x ∘ j)) := by
  unfold binary
  rw [holds_rename]
  have e : x ∘ Sum.elim i j = Sum.elim (x ∘ i) (x ∘ j) := by
    funext t; cases t <;> rfl
  rw [e]

def two (s t : ℕ) (a : Query R (Fin t ⊕ Fin s ⊕ Empty)) : Query R Empty :=
  .all s (.all t a)

def three (s t u : ℕ) (a : Query R (Fin u ⊕ Fin t ⊕ Fin s ⊕ Empty)) : Query R Empty :=
  .all s (.all t (.all u a))

theorem holds_two (c : R → k) (s t : ℕ) (a : Query R (Fin t ⊕ Fin s ⊕ Empty))
    (x : Empty → Ω) : holds c (two s t a) x ↔
      ∀ y z, holds c a (Sum.elim z (Sum.elim y x)) := by simp only [two,holds]

theorem holds_three (c : R → k) (s t u : ℕ) (a : Query R (Fin u ⊕ Fin t ⊕ Fin s ⊕ Empty))
    (x : Empty → Ω) : holds c (three s t u a) x ↔
      ∀ y z w, holds c a (Sum.elim w (Sum.elim z (Sum.elim y x))) := by simp only [three,holds]

end Q473Plus.Effect.Atlas.Query
