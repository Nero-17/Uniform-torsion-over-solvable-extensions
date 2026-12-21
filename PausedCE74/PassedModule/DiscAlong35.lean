import DiscValuation35
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open CornerTransport Q473Plus.Lie.Nearby Q473Plus.Lie.Primes Matrix
theorem weighted_copy_along35 {n r k : ℕ} {d : Fin n → ℕ}
    (ρ : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (P : Matrix (Fin r) (Σ i, Fin (m i) × Fin (d i)) ℂ)
    (Q : Matrix (Σ i, Fin (m i) × Fin (d i)) (Fin r) ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (act : ∀ (x : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
      (j : Fin n) (u : Fin (m j)) (k : Fin (d j)) (a : Fin r),
      (ρ x * P) a ⟨j,u,k⟩ = ∑ l, P a ⟨j,u,l⟩ * x j l k)
    (U VV : Matrix (Fin r) (Fin r) ℂ) (inv : VV * U = 1)
    (b : Module.Basis (Fin k) ℂ (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ))
    {R H : Type} [Ring R] [AddCommGroup H]
    (τ : R →+* Module.End ℤ H) (e : H ≃ₗ[ℤ] (Fin r → ℤ)) (x : Fin k → R)
    (same : ∀ i, (Int.castRingHom ℂ).mapMatrix (matrixAction τ e (x i)) =
      U * ρ (b i) * VV) :
    let D := (integralTraceGram12 (fun i => matrixAction τ e (x i))).det
    ∀ {V : Type} [CommRing V] [IsDomain V] (p : ℕ) [Fact p.Prime],
      (p : V) ≠ 0 → ¬ IsUnit (p : V) → (∀ x y : V, x ∣ y ∨ y ∣ x) →
      let δ := padicValNat p D.natAbs
      (D : V) ∣ (p : V)^δ ∧
      ∀ b₀ t : ℕ, (p : V)^t ∣ (p : V)^(2*δ+b₀) →
        t ≤ 2 * Nat.log p D.natAbs + b₀ := by
  intro D V _ _ p inst hn hu total δ
  obtain ⟨localD, bound⟩ := weighted_copy_valuation35 ρ m hm P Q hPQ hQP act U VV inv
    b τ e x same p hn hu total
  refine ⟨localD, ?_⟩
  intro b₀ t ret
  apply bound b₀ t
  change (p : V)^(t+b₀) ∣ (p : V)^(2*δ+2*b₀)
  rw [show 2*δ+2*b₀ = (2*δ+b₀)+b₀ by omega, pow_add, pow_add (p : V) (2*δ+b₀) b₀]
  exact mul_dvd_mul_right ret _

#print axioms weighted_copy_along35
end Q473Plus.Effect.RankTables
