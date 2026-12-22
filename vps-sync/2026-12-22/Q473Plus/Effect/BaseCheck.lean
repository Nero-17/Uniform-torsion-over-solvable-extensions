import Q473Plus.Effect.ProjectionChecks
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K]

def ambientFamily (F : GeometricFamily K) : GeometricFamily K :=
  { F with base := ∅, total := ∅ }

theorem fixed_sets_iff (F : GeometricFamily K) (S U : Set ↥F.B) (T W : Set ↥F.X) :
    ({ F with base := S, total := T } : GeometricFamily K) =
      { F with base := U, total := W } ↔ S = U ∧ T = W := by
  constructor
  · intro h
    have aux (G H : GeometricFamily K) (e : G = H) :
        HEq G.base H.base ∧ HEq G.total H.total := by
      cases e
      exact ⟨HEq.rfl,HEq.rfl⟩
    exact ⟨eq_of_heq (aux _ _ h).1,eq_of_heq (aux _ _ h).2⟩
  · rintro ⟨rfl,rfl⟩
    rfl

variable (P : Ranked K → Prop) (a : Subtype P)
  (V : ∀ i, Set ↥(a.val.family.powers.W i))

theorem base_check_iff
    (same base total : Subtype P → Bool)
    (S : Subtype P → Set ↥a.val.family.B) (T : Subtype P → Set ↥a.val.family.X)
    (ambient : ∀ b, same b = true ↔ ambientFamily b.val.family = ambientFamily a.val.family)
    (present : ∀ b, same b = true →
      b.val.family = { a.val.family with base := S b, total := T b })
    (base_eq : ∀ b, same b = true → (base b = true ↔
      S b = a.val.family.base ∩ (inv (a.val.family.powers.q 0) ⁻¹' V 0)ᶜ))
    (total_eq : ∀ b, same b = true → (total b = true ↔ T b = a.val.family.total))
    (b : Subtype P) :
    (same b && base b && total b) = true ↔ b.val.family = a.val.family.powers.basePart V := by
  rw [Bool.and_eq_true_iff,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨⟨hs,hb⟩,ht⟩
    rw [present b hs,(base_eq b hs).mp hb,(total_eq b hs).mp ht]
    rfl
  · intro h
    have hs := (ambient b).mpr (by rw [h]; rfl)
    rw [present b hs] at h
    have e := (fixed_sets_iff a.val.family (S b)
      (a.val.family.base ∩ (inv (a.val.family.powers.q 0) ⁻¹' V 0)ᶜ)
      (T b) a.val.family.total).mp h
    exact ⟨⟨hs,(base_eq b hs).mpr e.1⟩,(total_eq b hs).mpr e.2⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

