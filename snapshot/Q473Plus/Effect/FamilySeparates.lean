import Q473Plus.Effect.FamilyAction
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial RankTables
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {r p m : ℕ}

theorem family_separates (c : R → k) (one : R) (valid : Query R (Fin p))
    (variety : Query R (Fin p ⊕ Fin 1 × Fin r))
    (graph : Query R (Fin p ⊕ Fin 3 × Fin r))
    (X : (Fin p → Ω) → Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    (G : (Fin p → Ω) → Ideal (MvPolynomial (Fin 3 × Fin r) Ω))
    (hx : ∀ y, holds c valid y → (X y).IsRadical)
    (hg : ∀ y, holds c valid y → (G y).IsRadical)
    (vx : ∀ y, holds c valid y → ∀ z, holds c variety (Sum.elim y z) ↔ z ∈ zeroLocus Ω (X y))
    (vg : ∀ y, holds c valid y → ∀ z, holds c graph (Sum.elim y z) ↔ z ∈ zeroLocus Ω (G y))
    (slots : Fin m → Fin r → Fin p)
    (sep : ∀ u y, holds c valid u → holds c valid y → X u = X y → G u = G y →
      (∀ t, u ∘ slots t = y ∘ slots t) → u = y)
    (M : (Matrix (Fin r) (Fin r) Ω)ˣ) (x y u : Fin p → Ω)
    (hu : holds c valid u)
    (tx : ∀ z, holds c variety (Sum.elim x z) ↔ actTuple M.val z ∈ zeroLocus Ω (X u))
    (tg : ∀ z, holds c graph (Sum.elim x z) ↔ actTuple M.val z ∈ zeroLocus Ω (G u))
    (tm : ∀ t, ∃ h : M.val.mulVec (x ∘ slots t) ≠ 0,
      u ∘ slots t = normalizeProjective (M.val.mulVec (x ∘ slots t)) h) :
    (holds c (familyAction valid one variety graph)
      (Sum.elim (fun ij => M.val ij.1 ij.2) (Sum.elim x y)) ∧
      ∀ t, ∃ h : M.val.mulVec (x ∘ slots t) ≠ 0,
        y ∘ slots t = normalizeProjective (M.val.mulVec (x ∘ slots t)) h) ↔ u = y := by
  rw [familyAction_spec c one valid variety graph X G hx hg vx vg M x y u hu tx tg]
  constructor
  · rintro ⟨⟨hy,hX,hG⟩,hy'⟩
    apply sep u y hu hy hX hG
    intro t
    obtain ⟨_,h₁⟩ := tm t
    obtain ⟨_,h₂⟩ := hy' t
    exact h₁.trans h₂.symm
  · rintro rfl
    exact ⟨⟨hu,rfl,rfl⟩,tm⟩
end Q473Plus.Effect.Atlas.Query
