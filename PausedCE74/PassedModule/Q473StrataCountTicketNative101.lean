import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem countTicketNative101 {O T : Type*} (occurs : ℕ → Prop) (bound : T → ℕ)
    (t : T) (ht : ∀ k, occurs k → k ≤ bound t)
    (realized : ∀ k, (Fin k ↪ O) → occurs k) :
    Finite O ∧ Nat.card O ≤ bound t := by
  have hf : Finite O := by
    by_contra h
    letI := not_finite_iff_infinite.mp h
    have e : Fin (bound t + 1) ↪ O :=
      (⟨Fin.val, Fin.val_injective⟩ : Fin (bound t + 1) ↪ ℕ).trans (Infinite.natEmbedding O)
    exact (Nat.not_succ_le_self _) (ht _ (realized _ e))
  letI := Fintype.ofFinite O
  refine ⟨hf, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact ht _ (realized _ (Fintype.equivFin O).symm.toEmbedding)
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

