import Q473Plus.Effect.StdHilbertValues

namespace Q473Plus.Effect.RankTables.StandardChart
open Polynomial Q473Plus.Effect.Atlas

noncomputable def thetaPoly (m : ℕ) : Polynomial ℚ :=
  (C ((2 * level m : ℕ) : ℚ) * X) ^ (4*m) -
    (C ((2 * level m : ℕ) : ℚ) * X - 1) ^ (4*m)

private def thetaLinearCoeff (a b : ℚ) : ℕ → ℕ → ℚ
  | 0, n => if n = 0 then 1 else 0
  | d+1, 0 => thetaLinearCoeff a b d 0 * b
  | d+1, n+1 => thetaLinearCoeff a b d n * a + thetaLinearCoeff a b d (n+1) * b

def thetaCoeff (m n : ℕ) : ℚ :=
  thetaLinearCoeff ((2 * level m : ℕ) : ℚ) 0 (4*m) n -
    thetaLinearCoeff ((2 * level m : ℕ) : ℚ) (-1) (4*m) n

private theorem thetaLinearCoeff_spec (a b : ℚ) (d n : ℕ) :
    thetaLinearCoeff a b d n = ((C a * X + C b) ^ d).coeff n := by
  induction d generalizing n with
  | zero => simp [thetaLinearCoeff, coeff_one, eq_comm]
  | succ d ih =>
    rw [pow_succ, mul_add, ← mul_assoc, coeff_add, coeff_mul_C]
    cases n with
    | zero => simp [thetaLinearCoeff, ih]
    | succ n => rw [thetaLinearCoeff, ih, ih, coeff_mul_X, coeff_mul_C]

theorem thetaCoeff_spec (m n : ℕ) : thetaCoeff m n = (thetaPoly m).coeff n := by
  rw [thetaCoeff, thetaLinearCoeff_spec, thetaLinearCoeff_spec, thetaPoly, coeff_sub]
  simp [sub_eq_add_neg]

end Q473Plus.Effect.RankTables.StandardChart

