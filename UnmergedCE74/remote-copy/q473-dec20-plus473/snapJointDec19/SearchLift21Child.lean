import SearchLift19Tests

namespace Q473Plus.Effect.FiniteProof.Lift19
open Atlas Atlas.Query Project19

theorem child21 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p r s : ℕ}
    (l : Query K (Fin r ⊕ Fin s)) (π : Fin s → Fin p)
    (g child : Query K (Fin r ⊕ Fin p))
    (h : ∀ (x : Fin p → Ω) (y : Fin r → Ω), holds id g (Sum.elim y x) →
      holds id l (Sum.elim y (x ∘ π)) ∧ holds id child (Sum.elim y x)) :
    holds id (childTest g (.both (rename (Sum.map id π) l) child))
      (Empty.elim : Empty → Ω) := by
  apply (childTest_spec g (.both (rename (Sum.map id π) l) child)).mpr
  intro x y hy
  have he : (Sum.elim y x) ∘ Sum.map (id : Fin r → Fin r) π = Sum.elim y (x ∘ π) := by
    funext j
    cases j <;> rfl
  rw [holds, holds_rename, he]
  exact h x y hy

#print axioms child21
end Q473Plus.Effect.FiniteProof.Lift19
