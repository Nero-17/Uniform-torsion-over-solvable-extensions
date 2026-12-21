import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem sampleEmbeddingNative107 {k : ℕ} (P : Fin k → Prop) :
    ∃ e : Fin (Nat.card {i : Fin k // P i}) ↪ Fin k, ∀ j, P (e j) := by
  classical
  rw [Nat.card_eq_fintype_card]
  let e := (Fintype.equivFin {i : Fin k // P i}).symm
  refine ⟨⟨fun j => (e j).val, Subtype.val_injective.comp e.injective⟩, ?_⟩
  intro j
  exact (e j).property
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
