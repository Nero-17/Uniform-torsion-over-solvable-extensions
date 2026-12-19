import Q473Plus.Effect.MarkedAction
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r p m : ℕ}

def guardedAction (valid : Query R (Fin p)) (slots : Fin m → Fin r → Fin p)
    (one : R) (q : Query R ((Fin r × Fin r) ⊕ Fin p ⊕ Fin p)) :=
  both (rename (Sum.inr ∘ Sum.inl) valid) (both q (atom (markedAction one r slots)))

theorem guardedAction_spec (c : R → k) (one : R) (hone : c one = 1)
    (valid : Query R (Fin p)) (slots : Fin m → Fin r → Fin p)
    (q : Query R ((Fin r × Fin r) ⊕ Fin p ⊕ Fin p))
    (move : ((Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) → (Fin p → Ω) → Fin p → Ω)
    (graph : ∀ (M : (Matrix (Fin r) (Fin r) Ω)ˣ) x y, holds c valid x → (
      (holds c q (Sum.elim (fun ij => M.val ij.1 ij.2) (Sum.elim x y)) ∧
        ∀ t, ∃ h : M.val.mulVec (x ∘ slots t) ≠ 0,
          y ∘ slots t = RankTables.normalizeProjective (M.val.mulVec (x ∘ slots t)) h) ↔
      move (frameEquiv M) x = y)) (x y : Fin p → Ω) :
    holds c (unitExists one r (guardedAction valid slots one q)) (Sum.elim x y) ↔
      holds c valid x ∧ ∃ g, move g x = y := by
  rw [unitExists_spec c one hone]
  simp only [guardedAction,holds,holds_rename,markedAction_spec,Function.comp_def,
    Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨M,hv,h⟩
    exact ⟨hv,_,(graph M x y hv).mp h⟩
  · rintro ⟨hv,g,hg⟩
    obtain ⟨M,rfl⟩ := frameEquiv.surjective g
    exact ⟨M,hv,(graph M x y hv).mpr hg⟩
end Q473Plus.Effect.Atlas.Query
