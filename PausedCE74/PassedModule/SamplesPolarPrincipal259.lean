import SamplesPolarProject256
namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query

theorem polarPrincipal259 {β Z Y M : Type} [Field M] {n : ℕ}
    (branch : β → ℕ ⊕ (β × β)) (P : β → Fin n → Z → Y → Prop) (F : β → Z → Y → M)
    (left : ∀ x l r, branch x = .inr (l,r) → ∀ j z y,
      P x j z y → F x z y = 0 → P l j z y)
    (right : ∀ x l r, branch x = .inr (l,r) → ∀ j z y,
      P x j z y → F x z y ≠ 0 → P r j z y) :
    ∀ x l r, branch x = .inr (l,r) → ∀ j z y,
      P x j z y → P l j z y ∨ P r j z y := by
  intro x l r hbranch j z y hp
  by_cases h : F x z y = 0
  · exact Or.inl (left x l r hbranch j z y hp h)
  · exact Or.inr (right x l r hbranch j z y hp h)

#print axioms polarPrincipal259
end Q473Plus.Effect.FiniteProof.Leaf19
