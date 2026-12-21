import SamplesPolarChoose264
namespace Q473Plus.Effect.FiniteProof
theorem polarRank268 {β : Type} (rank : β → ℕ) (branch : β → ℕ ⊕ (β × β)) (bound : β → ℕ)
    (decrease : ∀ x l r, branch x = .inr (l,r) → rank l < rank x ∧ rank r < rank x) :
    ∀ x l r, polarRelabel263 branch bound x = .inr (l,r) → rank l < rank x ∧ rank r < rank x := by
  intro x l r h
  exact decrease x l r ((polarRelabel263_right branch bound x l r).mp h)
#print axioms polarRank268
end Q473Plus.Effect.FiniteProof
