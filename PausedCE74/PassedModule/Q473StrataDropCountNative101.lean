import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem rankDropCountNative101 (rank c : ℕ → ℕ) (n : ℕ)
    (hzero : c 0 = 0)
    (step : ∀ i, i < n →
      (rank (i + 1) < rank i ∧ c (i + 1) = c i + 1) ∨
      (rank (i + 1) = rank i ∧ c (i + 1) = c i)) :
    c n ≤ rank 0 ∧ c n ≤ n := by
  have aux : ∀ i, i ≤ n → rank i + c i ≤ rank 0 ∧ c i ≤ i := by
    intro i
    induction i with
    | zero => intro _; simp [hzero]
    | succ i ih =>
      intro hi
      obtain ⟨hr, hc⟩ := ih (Nat.le_of_succ_le hi)
      rcases step i hi with ⟨hd, he⟩ | ⟨hd, he⟩ <;> omega
  obtain ⟨hr, hc⟩ := aux n le_rfl
  exact ⟨le_trans (Nat.le_add_left _ _) hr, hc⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
