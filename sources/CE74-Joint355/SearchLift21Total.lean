import SearchLift19Tests
namespace Q473Plus.Effect.FiniteProof.Lift19
open Atlas Atlas.Query Project19

theorem total21 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p r : ℕ}
    (dom : Query K (Fin p)) (g : Query K (Fin r ⊕ Fin p))
    (h : ∀ x : Fin p → Ω, holds id dom x → ∃ y : Fin r → Ω, holds id g (Sum.elim y x)) :
    holds id (totalQuery dom g) (Empty.elim : Empty → Ω) := by
  rw [totalQuery, holds]
  intro x
  rw [holds, holds_rename, holds]
  intro hx
  obtain ⟨y, hy⟩ := h x hx
  refine ⟨y, ?_⟩
  have re : (Sum.elim y (Sum.elim x (Empty.elim : Empty → Ω))) ∘
      (Sum.map (id : Fin r → Fin r) (Sum.inl : Fin p → Fin p ⊕ Empty)) =
      Sum.elim y x := by
    funext j
    cases j <;> rfl
  rw [holds_rename, re]
  exact hy

#print axioms total21
end Q473Plus.Effect.FiniteProof.Lift19
