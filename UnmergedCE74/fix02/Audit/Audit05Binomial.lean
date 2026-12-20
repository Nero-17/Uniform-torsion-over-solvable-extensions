import Mathlib

namespace Q473Plus.Effect.RankTables

variable {R : Type*} [Ring R]

private theorem audit05_linear_remainder (x : R) (n : ℕ) :
    ∃ z : R, (1 + x)^n = 1 + (n : R) * x + x^2 * z := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨(n : R) + z + x * z, ?_⟩
    rw [pow_succ', hz, Nat.cast_succ]
    noncomm_ring [(Nat.cast_commute n x).symm.eq]

theorem audit05_binomial_nonthree (w : R) (j s : ℕ) (hs : s.Prime) (hne : s ≠ 3) :
    Nat.Coprime s 3 ∧ ∃ z : R,
      (1 + (3:R)^(j+1) * w)^s =
        1 + (3:R)^(j+1) * ((s:R) * w) + (3:R)^(j+2) * z := by
  refine ⟨(Nat.coprime_primes hs (by decide : Nat.Prime 3)).2 hne, ?_⟩
  obtain ⟨z,hz⟩ := audit05_linear_remainder ((3:R)^(j+1) * w) s
  refine ⟨(3:R)^j * w^2 * z, ?_⟩
  have hw : Commute ((3:R)^(j+1)) w := by
    exact (show Commute (3:R) w by unfold Commute SemiconjBy; noncomm_ring).pow_left _
  rw [hz, hw.mul_pow, ← mul_assoc (s:R), (Nat.cast_commute s ((3:R)^(j+1))).eq,
    mul_assoc ((3:R)^(j+1)) (s:R), ← pow_mul, show (j+1)*2 = j+2+j by omega,
    pow_add (3:R) (j+2) j]
  simp only [mul_assoc]

theorem audit05_binomial_three (w : R) (j : ℕ) :
    ∃ z : R, (1 + (3:R)^(j+1) * w)^3 =
      1 + (3:R)^(j+2) * w + (3:R)^(j+3) * z := by
  refine ⟨(3:R)^j * w^2 + (3:R)^j * (3:R)^j * w^3, ?_⟩
  have hw : Commute ((3:R)^(j+1)) w := by
    exact (show Commute (3:R) w by unfold Commute SemiconjBy; noncomm_ring).pow_left _
  have cube (x : R) : (1+x)^3 = 1 + 3*x + 3*x^2 + x^3 := by noncomm_ring
  rw [cube, hw.mul_pow, hw.mul_pow, ← pow_mul, ← pow_mul,
    show (j+1)*2 = (j+2)+j by omega, show (j+1)*3 = (j+3)+(j+j) by omega,
    pow_add (3:R) (j+2) j, pow_add (3:R) (j+3) (j+j), pow_add (3:R) j j,
    pow_succ' (3:R) (j+2), pow_succ' (3:R) (j+1)]
  noncomm_ring

end Q473Plus.Effect.RankTables
