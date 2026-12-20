import HilbertFrameAction

namespace Q473Plus.Effect.Payload
open Atlas

theorem HilbertFrameAction.allFrameRelations
    {K L R V : Type} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module L V] {r n : ℕ}
    {c : R → K} {orbit : Query R (Fin n ⊕ Fin n)}
    {embed : (V ≃ₗ[L] (Fin r → L)) → Fin n → L}
    (h : HilbertFrameAction c orbit embed)
    (relation : (Fin n → L) → Prop)
    (seed : ∃ a, relation (embed a))
    (stable : ∀ x z, relation x → Query.holds c orbit (Sum.elim x z) → relation z) :
    ∀ b, relation (embed b) := by
  obtain ⟨a, ha⟩ := seed
  intro b
  exact stable _ _ ha (h.action.1 a b)

end Q473Plus.Effect.Payload
