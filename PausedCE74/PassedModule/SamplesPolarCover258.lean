import SamplesPolarProject256
namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query

theorem polarCover258 {β Z V Y : Type} {n : ℕ}
    (branch : β → ℕ ⊕ (β × β)) (sat : β → Z → V → Prop)
    (inv : Z → V → Prop) (proj : V → Y) (P : β → Fin n → Z → Y → Prop)
    (spec : ∀ x z v, sat x z v ↔ inv z v ∧ ∃ j, P x j z (proj v))
    (cover : ∀ x l r, branch x = .inr (l,r) → ∀ j z y,
      P x j z y → P l j z y ∨ P r j z y) :
    ∀ x l r, branch x = .inr (l,r) → ∀ z v, sat x z v → sat l z v ∨ sat r z v := by
  intro x l r hbranch z v hv
  obtain ⟨hi,j,hj⟩ := (spec x z v).mp hv
  rcases cover x l r hbranch j z (proj v) hj with hl | hr
  · exact Or.inl ((spec l z v).mpr ⟨hi,j,hl⟩)
  · exact Or.inr ((spec r z v).mpr ⟨hi,j,hr⟩)

#print axioms polarCover258
end Q473Plus.Effect.FiniteProof.Leaf19
