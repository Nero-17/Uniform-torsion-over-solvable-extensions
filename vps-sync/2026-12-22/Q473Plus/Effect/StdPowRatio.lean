import Mathlib

namespace Q473Plus.Effect.Atlas.Query

theorem pow_ratio (a t : ℕ) (h : 1 ≤ t) :
    (t+1)^(a+1) ≤ (t+2^(a+1)) * t^a := by
  have aux (n : ℕ) : (t+1)^(n+1) + t^n ≤ (t+2^(n+1)) * t^n := by
    induction n with
    | zero => simp [add_assoc]
    | succ n ih =>
      have bound : (t + 2^(n+1)) * t^n * (t+1) ≤
          (t + 2^(n+2)) * t^(n+1) + t^n := by
        have hp : 1 ≤ 2^(n+1) := by exact Nat.one_le_pow _ _ (by decide : 0 < 2)
        rw [pow_succ 2 (n+1), pow_succ t n]
        calc
          _ = ((t + 2^(n+1)) * (t+1)) * t^n := by ring
          _ ≤ ((t + 2^(n+1)*2) * t + 1) * t^n := by
            apply Nat.mul_le_mul_right
            nlinarith [Nat.sub_add_cancel h, Nat.mul_le_mul_right (t-1) hp, congrArg (fun x => 2^(n+1) * x) (Nat.sub_add_cancel h)]
          _ = _ := by ring
      have step := (Nat.mul_le_mul_right (t+1) ih).trans bound
      rw [add_mul, ← pow_succ (t+1) (n+1), mul_add (t^n) t 1, mul_one, ← pow_succ t n] at step
      rw [← add_assoc] at step
      exact Nat.le_of_add_le_add_right step
  exact (Nat.le_add_right _ _).trans (aux a)

end Q473Plus.Effect.Atlas.Query



