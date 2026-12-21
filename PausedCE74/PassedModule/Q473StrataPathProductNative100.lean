import Q473StrataTowerBoundNative99
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem pathProductBoundNative100 (ds : List ℕ) (B : ℕ → ℕ)
    (step : ∀ i (hi : i < ds.length), B i ≤ ds[i] * B (i + 1)) :
    B 0 ≤ ds.prod * B ds.length := by
  induction ds generalizing B with
  | nil => simp
  | cons d ds ih =>
    have first : B 0 ≤ d * B 1 := by
      have h := step 0 (by simp)
      rw [List.getElem_cons_zero] at h
      exact h
    have tail : ∀ i (hi : i < ds.length), B (i + 1) ≤ ds[i] * B (i + 1 + 1) := by
      intro i hi
      have h := step (i + 1) (by simpa using hi)
      rw [List.getElem_cons_succ] at h
      exact h
    have h := ih (fun i => B (i + 1)) tail
    rw [List.prod_cons, List.length_cons, mul_assoc]
    exact first.trans (Nat.mul_le_mul_left d h)
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

