import SamplesPolarRelabel263
namespace Q473Plus.Effect.FiniteProof

theorem polarChoose264 {β : Type} (branch : β → ℕ ⊕ (β × β)) (valid : β → ℕ → Prop)
    (leaf : ∀ x k, branch x = .inl k → ∃ d, valid x d) :
    ∃ bound : β → ℕ, ∀ x t, polarRelabel263 branch bound x = .inl t → valid x t := by
  classical
  have bounds : ∀ x, ∃ d, ∀ k, branch x = .inl k → valid x d := by
    intro x
    cases h : branch x with
    | inl k =>
      obtain ⟨d,hd⟩ := leaf x k h
      exact ⟨d,fun _ _ => hd⟩
    | inr lr =>
      refine ⟨0,?_⟩
      intro k hk
      cases hk
  choose bound hb using bounds
  refine ⟨bound,?_⟩
  intro x t ht
  obtain ⟨k,hk,rfl⟩ := (polarRelabel263_left branch bound x t).mp ht
  exact hb x k hk

#print axioms polarChoose264
end Q473Plus.Effect.FiniteProof
