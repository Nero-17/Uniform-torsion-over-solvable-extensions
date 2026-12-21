import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem flatBudgetNative104 (c flat : ℕ → ℕ) (n : ℕ) (hc : c 0 = 0) (hf : flat 0 = 0)
    (step : ∀ i < n, (c (i+1) = c i + 1 ∧ flat (i+1) = flat i) ∨
      (c (i+1) = c i ∧ flat (i+1) = flat i + 1)) :
    n = c n + flat n := by
  induction n with
  | zero => simp [hc,hf]
  | succ n ih =>
    have h := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    rcases step n (Nat.lt_succ_self _) with h' | h' <;> omega
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
