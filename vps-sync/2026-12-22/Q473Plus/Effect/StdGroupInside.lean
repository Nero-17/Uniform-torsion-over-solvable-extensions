import Q473Plus.Effect.PointBind

namespace Q473Plus.Effect.Atlas.Query
open Q473Plus.Effect.RankTables
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r : ℕ}
    (one : R) (P : Query R (Fin r ⊕ I))
    (G : Query R (Fin r ⊕ Fin r ⊕ Fin r ⊕ I))

private def insidePointAt {J : Type} (u : Fin r → J) (i : I → J) : Query R J :=
  rename (Sum.elim u i) (normPoint one P)

private theorem insidePointAt_spec {J : Type} (c : R → k)
    (u : Fin r → J) (i : I → J) (x : J → Ω) :
    holds c (insidePointAt one P u i) x ↔ x ∘ u ∈ normCarrier c P (x ∘ i) := by
  have e : x ∘ Sum.elim u i = Sum.elim (x ∘ u) (x ∘ i) := by
    funext j
    cases j <;> rfl
  rw [insidePointAt, holds_rename, e, normPoint_spec]

def groupInside : Query R I :=
  .all r <| .all r <| .all r <|
  .imp (normQuery one (r := r) (Sum.inr ∘ Sum.inr ∘ Sum.inl)) <|
  .imp (normQuery one (r := r) (Sum.inr ∘ Sum.inl)) <|
  .imp (normQuery one (r := r) Sum.inl) <|
  .imp (opAt G (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)
    Sum.inl (Sum.inr ∘ Sum.inr ∘ Sum.inr)) <|
  .both (insidePointAt one P (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr ∘ Sum.inr)) <|
  .both (insidePointAt one P (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr ∘ Sum.inr))
    (insidePointAt one P Sum.inl (Sum.inr ∘ Sum.inr ∘ Sum.inr))

theorem groupInside_spec (c : R → k) (x : I → Ω) :
    holds c (groupInside one P G) x ↔ ∀ a b d : Fin r → Ω,
      normalized a → normalized b → normalized d →
      holds c G (Sum.elim a (Sum.elim b (Sum.elim d x))) →
      a ∈ normCarrier c P x ∧ b ∈ normCarrier c P x ∧ d ∈ normCarrier c P x := by
  unfold groupInside
  simp only [holds, normQuery_spec, opAt_spec, insidePointAt_spec]
  <;> rfl

end Q473Plus.Effect.Atlas.Query

