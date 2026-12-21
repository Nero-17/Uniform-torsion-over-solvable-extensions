import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem rootMaxNative107 {k : ℕ} {B : Type*}
    (q : Fin k → B) (hk : 0 < k) :
    ∃ i : Fin k, ∀ b : B,
      Nat.card {j : Fin k // q j = b} ≤ Nat.card {j : Fin k // q j = q i} := by
  classical
  let count := fun b : B => Nat.card {j : Fin k // q j = b}
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => count (q j)) hne
  refine ⟨i, ?_⟩
  intro b
  by_cases h : ∃ j, q j = b
  · obtain ⟨j, rfl⟩ := h
    exact hi j (Finset.mem_univ _)
  · letI : IsEmpty {j : Fin k // q j = b} := ⟨fun j => h ⟨j.val, j.property⟩⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff.mpr (inferInstance : IsEmpty {j : Fin k // q j = b})]
    exact Nat.zero_le _
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

