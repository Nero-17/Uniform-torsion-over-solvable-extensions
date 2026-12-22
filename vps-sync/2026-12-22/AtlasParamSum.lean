import Mathlib.Logic.Equiv.Fin.Basic

namespace Q473Plus.Effect.Atlas.Query

theorem parameterSum {L : Type} {c d : ℕ} (z : Fin c → L) (t : Fin d → L) :
    ∃ (u : Fin (c+d) → L) (i : Fin c → Fin (c+d)) (j : Fin d → Fin (c+d)),
      u ∘ i = z ∧ u ∘ j = t := by
  let e : Fin c ⊕ Fin d ≃ Fin (c+d) := finSumFinEquiv
  refine ⟨Sum.elim z t ∘ e.symm, e ∘ Sum.inl, e ∘ Sum.inr, ?_, ?_⟩
  · funext k
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
  · funext k
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]

end Q473Plus.Effect.Atlas.Query
