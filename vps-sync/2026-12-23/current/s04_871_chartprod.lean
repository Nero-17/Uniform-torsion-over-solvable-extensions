import Q473Plus.Effect.ChartSectionSpace

namespace Q473Plus.Effect

variable {k S J : Type} [Field k] [Field S] [Algebra k S]

theorem chartFactor_nsmul871 (h t : J → Sˣ) (d : ℤ × ℤ) (i : J) (m : ℕ) :
    chartFactor h t (m • d) i = chartFactor h t d i ^ m := by
  induction m with
  | zero => simp [chartFactor]
  | succ m ih => rw [succ_nsmul, factor_add, ih, pow_succ]

theorem chart_local871 (h t : J → Sˣ) (a m : ℕ) (s x : S) (i : J) :
    (s ^ m * x) * chartFactor h t (0, ↑(m * a)) i =
      (s * chartFactor h t (-1, a) i) ^ m * (x * chartFactor h t (m, 0) i) := by
  have hd : ((0, ↑(m * a)) : ℤ × ℤ) =
      m • ((-1, ↑a) : ℤ × ℤ) + ((↑m, 0) : ℤ × ℤ) := by
    apply Prod.ext <;> simp [nsmul_eq_mul]
  rw [hd, factor_add, chartFactor_nsmul871, mul_pow, mul_mul_mul_comm (s ^ m) x]

theorem chart_prod871 (A : J → Subalgebra k S) (h t : J → Sˣ)
    (a : ℕ) (s : S) (hs : s ∈ chartSpace A h t (-1, a)) :
    ∀ m : ℕ, ∀ x ∈ chartSpace A h t (m, 0),
      s ^ m * x ∈ chartSpace A h t (0, ↑(m * a)) := by
  intro m x hx i
  rw [chart_local871 h t a m s x i]
  exact (A i).mul_mem ((A i).pow_mem (hs i) m) (hx i)

end Q473Plus.Effect
