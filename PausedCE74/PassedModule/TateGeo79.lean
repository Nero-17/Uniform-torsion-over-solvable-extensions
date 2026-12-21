import Mathlib
namespace Q473Plus
theorem compatibleRoots79 {L : Type*} [Field L] [IsAlgClosed L]
    {p : ℕ} [Fact p.Prime] (z : L) (hz : z ^ p = 1) (hne : z ≠ 1) :
    ∃ ζ : ℕ → L, ζ 0 = z ∧ (∀ n, ζ (n+1) ^ p = ζ n) ∧
      (∀ n, ζ n ^ (p ^ n) = z) ∧
      (∀ n, ζ n ^ (p ^ (n+1)) = 1) ∧
      (∀ n, ζ n ^ (p ^ n) ≠ 1) := by
  have hp : p ≠ 0 := (Fact.out : Nat.Prime p).ne_zero
  choose root hroot using fun a : L => IsAlgClosed.exists_pow_nat_eq a (Nat.pos_of_ne_zero hp)
  let ζ : ℕ → L := Nat.rec z (fun _ a => root a)
  have step (n : ℕ) : ζ (n+1) ^ p = ζ n := hroot (ζ n)
  have lower (n : ℕ) : ζ n ^ (p ^ n) = z := by
    induction n with
    | zero => change z ^ (p ^ 0) = z; rw [pow_zero, pow_one]
    | succ n ih => rw [pow_succ', pow_mul, step, ih]
  refine ⟨ζ, rfl, step, lower, ?_, ?_⟩
  · intro n
    rw [pow_succ, pow_mul, lower, hz]
  · intro n
    rw [lower]
    exact hne
end Q473Plus

