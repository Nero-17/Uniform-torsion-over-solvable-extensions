import Q473Plus.Lie.TraceRank

namespace Q473Plus.Lie.Primes
open Matrix

theorem matrix_unit_trace_dual_ce74 {N I : Type} [Fintype N] [DecidableEq N]
    [DecidableEq I] (e : I → I → Matrix N N ℂ) (m : ℕ) (hm : 0 < m)
    (mul : ∀ i j k l, e i j * e k l = if j = k then e i l else 0)
    (diag : ∀ i, (e i i).trace = (m : ℂ)) (i j k l : I) :
    (e i j * ((m : ℂ)⁻¹ • e l k)).trace =
      if (i,j) = (k,l) then 1 else 0 := by
  have hn : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Matrix.mul_smul, Matrix.trace_smul, mul]
  by_cases hj : j = l
  · subst l
    by_cases hi : i = k
    · subst k
      simp [diag, hn]
    · have hz : (e i k).trace = 0 := by
        calc
          _ = (e i i * e i k).trace := by simp [mul]
          _ = (e i k * e i i).trace := Matrix.trace_mul_comm _ _
          _ = 0 := by simp [mul, Ne.symm hi]
      simp [hi, hz]
  · simp [hj]

end Q473Plus.Lie.Primes
