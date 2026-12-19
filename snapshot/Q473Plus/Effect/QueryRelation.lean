import Q473Plus.Effect.OrbitQuery
namespace Q473Plus.Effect.Atlas.Query
variable {R I k Ω : Type} {p : ℕ} [Field k] [Field Ω] [Algebra k Ω]

def relation (D : PresentationCode R p) (i : Fin p → I) (j : Fin D.1 → I) : Query R I :=
  .some D.2.1 (.atom (D.2.2.2.relabel
    (Sum.elim (Sum.inr ∘ i) (Sum.elim (Sum.inr ∘ j) Sum.inl))))

theorem holds_relation (c : R → k) (D : PresentationCode R p) (i : Fin p → I)
    (j : Fin D.1 → I) (x : I → Ω) :
    holds c (relation D i j) x ↔ Joint.relation D.2.2.2 c (x ∘ i) (x ∘ j) := by
  simp only [relation, holds, Test.holds_relabel, Joint.relation]
  apply exists_congr
  intro u
  have e : Sum.elim u x ∘ Sum.elim (Sum.inr ∘ i) (Sum.elim (Sum.inr ∘ j) Sum.inl) =
      Sum.elim (x ∘ i) (Sum.elim (x ∘ j) u) := by
    funext t
    rcases t with t | t | t <;> rfl
  rw [e]
end Q473Plus.Effect.Atlas.Query
