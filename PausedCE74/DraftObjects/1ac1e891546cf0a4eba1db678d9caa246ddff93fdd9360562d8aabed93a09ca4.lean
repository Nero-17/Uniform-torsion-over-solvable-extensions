import MetricSharpGram

namespace Q473Plus.Effect.RankTables
open Module

theorem audit06_discriminant {L W : Type} [AddCommGroup L]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {k m P : ℕ}
    (hm : 0 < m) (hp : 1 ≤ P) (hk : k ≤ 4*m^2)
    (basis : Basis (Fin k) ℤ L) (b : Fin k → L)
    (ind : ∀ c : Fin k → ℤ, (∑ i, c i • b i) = 0 → c = 0)
    (f : L →+ W) (p : L →+ L →+ ℤ)
    (innerp : ∀ x y, (p x y : ℝ) = inner ℝ (f x) (f y))
    (short : ∀ i, ‖f (b i)‖ ≤ Real.sqrt (2*(m:ℝ)) * (P:ℝ)^(2*(4*m^2-1))) :
    (Matrix.of fun i j => p (basis i) (basis j)).det.natAbs ≤
      (2*m*P^(4*(4*m^2-1)))^(4*m^2) := by
  have h := sharp_metric_gram basis b ind f p innerp _ (by positivity) short
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul,
      show 2*(4*m^2-1)*2 = 4*(4*m^2-1) by ring] at h
  have h' : (Matrix.of fun i j => p (basis i) (basis j)).det.natAbs ≤
      (2*m*P^(4*(4*m^2-1)))^k := by exact_mod_cast h
  exact h'.trans (Nat.pow_le_pow_right (by positivity) hk)

end Q473Plus.Effect.RankTables
