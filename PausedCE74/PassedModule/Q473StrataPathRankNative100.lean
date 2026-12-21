import Q473StrataTowerBoundNative99
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem pathRankBoundNative100 (rank : ℕ → ℕ) (n : ℕ)
    (drop : ∀ i, i < n → rank (i + 1) < rank i) :
    ∀ i, i ≤ n → rank i + i ≤ rank 0 := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have hprev := ih (Nat.le_of_succ_le hi)
    have hdrop := drop i hi
    omega
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
