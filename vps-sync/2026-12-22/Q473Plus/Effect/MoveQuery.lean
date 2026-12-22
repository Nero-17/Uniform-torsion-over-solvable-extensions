import Q473Plus.Effect.UnitExists
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r p : ℕ}

noncomputable def frameEquiv :
    (Matrix (Fin r) (Fin r) Ω)ˣ ≃* ((Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv Ω (Fin r → Ω))

theorem move_spec (c : R → k) (one : R) (hone : c one = 1)
    (q : Query R ((Fin r × Fin r) ⊕ Fin p ⊕ Fin p))
    (move : ((Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) → (Fin p → Ω) → Fin p → Ω)
    (graph : ∀ (M : (Matrix (Fin r) (Fin r) Ω)ˣ) x y,
      holds c q (Sum.elim (fun ij => M.val ij.1 ij.2) (Sum.elim x y)) ↔
        move (frameEquiv M) x = y) (x y : Fin p → Ω) :
    holds c (unitExists one r q) (Sum.elim x y) ↔ ∃ g, move g x = y := by
  rw [unitExists_spec c one hone]
  constructor
  · rintro ⟨M,hM⟩
    exact ⟨_,(graph M x y).mp hM⟩
  · rintro ⟨g,hg⟩
    obtain ⟨M,rfl⟩ := frameEquiv.surjective g
    exact ⟨M,(graph M x y).mpr hg⟩
end Q473Plus.Effect.Atlas.Query
