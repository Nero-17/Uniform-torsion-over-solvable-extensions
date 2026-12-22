import Q473Plus.Effect.StdBinomial

namespace Q473Plus.Effect.RankTables.StandardChart
open Polynomial

private def binProductCoeff (b : ℕ) : ℕ → ℕ → ℚ
  | 0, n => if n = 0 then 1 else 0
  | j+1, 0 => binProductCoeff b j 0 * ((j : ℚ) + 1 - b)
  | j+1, n+1 => binProductCoeff b j n + binProductCoeff b j (n+1) * ((j : ℚ) + 1 - b)

def binCoeff (b j n : ℕ) : ℚ :=
  (j.factorial : ℚ)⁻¹ * binProductCoeff b j n

private theorem binProductCoeff_spec (b j n : ℕ) :
    binProductCoeff b j n =
      (∏ i ∈ Finset.range j, (X + C ((i : ℚ) + 1 - b))).coeff n := by
  induction j generalizing n with
  | zero => simp [binProductCoeff, coeff_one]
  | succ j ih =>
    rw [Finset.prod_range_succ, mul_add, coeff_add, coeff_mul_C]
    cases n with
    | zero => simp [binProductCoeff, ih]
    | succ n => rw [binProductCoeff, ih, ih, coeff_mul_X]

theorem binCoeff_spec (b j n : ℕ) : binCoeff b j n = (binPoly b j).coeff n := by
  rw [binCoeff, binProductCoeff_spec, binPoly, coeff_C_mul]

end Q473Plus.Effect.RankTables.StandardChart

