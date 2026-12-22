import Q473Plus.Effect.AbelianQuery
import Q473Plus.Effect.QueryEqual

namespace Q473Plus.Effect.Atlas.Query
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r : ℕ}
    (one : R) (P : Query R (Fin r ⊕ I))
    (G : Query R (Fin r ⊕ Fin r ⊕ Fin r ⊕ I))

def functionQuery : Query R I :=
  allPt (normPoint one P) id <|
  allPt (normPoint one P) Sum.inr <|
  somePt (normPoint one P) (Sum.inr ∘ Sum.inr) <|
  .both (opAt G (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl) Sum.inl
    (Sum.inr ∘ Sum.inr ∘ Sum.inr)) <|
  allPt (normPoint one P) (Sum.inr ∘ Sum.inr ∘ Sum.inr) <|
  .imp (opAt G (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)
    (Sum.inr ∘ Sum.inr ∘ Sum.inl) Sum.inl (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr)) <|
  equal one (n := r) Sum.inl (Sum.inr ∘ Sum.inl)

theorem functionQuery_spec (c : R → k) (x : I → Ω) :
    holds c (functionQuery one P G) x ↔ ∀ a b : normCarrier c P x,
      ∃! d : normCarrier c P x, holds c G (Sum.elim a.val (Sum.elim b.val (Sum.elim d.val x))) := by
  rw [functionQuery, allPt_spec]
  apply forall_congr'
  intro a
  rw [allPt_spec]
  apply forall_congr'
  intro b
  rw [somePt_spec]
  unfold ExistsUnique
  apply exists_congr
  intro d
  rw [holds, opAt_spec, allPt_spec]
  apply and_congr Iff.rfl
  apply forall_congr'
  intro e
  rw [holds, opAt_spec, holds_equal]
  exact imp_congr Iff.rfl (show e.val = d.val ↔ e = d from
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)

end Q473Plus.Effect.Atlas.Query

