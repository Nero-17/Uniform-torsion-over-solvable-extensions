import WeightedInt12

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open CornerTransport Q473Plus.Lie.Nearby Q473Plus.Lie.Primes Matrix

theorem weighted_disc_power24 {n r k : ℕ} {d : Fin n → ℕ}
    (ρ : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (P : Matrix (Fin r) (Σ i, Fin (m i) × Fin (d i)) ℂ)
    (Q : Matrix (Σ i, Fin (m i) × Fin (d i)) (Fin r) ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (act : ∀ (x : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
      (j : Fin n) (u : Fin (m j)) (k : Fin (d j)) (a : Fin r),
      (ρ x * P) a ⟨j,u,k⟩ = ∑ l, P a ⟨j,u,l⟩ * x j l k)
    (U V : Matrix (Fin r) (Fin r) ℂ) (inv : V * U = 1)
    (b : Module.Basis (Fin k) ℂ (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ))
    {R H : Type} [Ring R] [AddCommGroup H]
    (τ : R →+* Module.End ℤ H) (e : H ≃ₗ[ℤ] (Fin r → ℤ)) (x : Fin k → R)
    (same : ∀ i, (Int.castRingHom ℂ).mapMatrix (matrixAction τ e (x i)) =
      U * ρ (b i) * V) :
    let D := (integralTraceGram12 (fun i => matrixAction τ e (x i))).det
    D ≠ 0 ∧ ∀ p : ℕ, p.Prime → ∀ a : ℕ, (p : ℤ)^a ∣ D →
      p^a ≤ D.natAbs ∧ a ≤ Nat.log p D.natAbs := by
  intro D
  have hn : D ≠ 0 := weighted_int12 ρ m hm P Q hPQ hQP act U V inv b τ e x same
  refine ⟨hn, ?_⟩
  intro p hp a hd
  have hdiv : p^a ∣ D.natAbs := by
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hdiv
  exact ⟨hle, (Nat.le_log_iff_pow_le hp.one_lt (Int.natAbs_ne_zero.mpr hn)).mpr hle⟩

#print axioms weighted_disc_power24
end Q473Plus.Effect.RankTables
