import DiscPower24

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open CornerTransport Q473Plus.Lie.Nearby Q473Plus.Lie.Primes Matrix

theorem weighted_copy_bound24 {n r k : ℕ} {d : Fin n → ℕ}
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
    ∀ {V : Type} [CommRing V] [IsDomain V] (p : ℕ), p.Prime →
      (p : V) ≠ 0 → ¬ IsUnit (p : V) →
      ∀ δ b₀ t : ℕ, (p : ℤ)^δ ∣ D →
        (p : V)^(t+b₀) ∣ (p : V)^(2*δ+2*b₀) →
        t ≤ 2 * Nat.log p D.natAbs + b₀ := by
  intro D V _ _ p hp hn hu δ b₀ t hd ret
  have hδ := ((weighted_disc_power24 ρ m hm P Q hPQ hQP act U VV inv b τ e x same).2 p hp δ hd).2
  have he : t+b₀ ≤ 2*δ+2*b₀ := by
    by_contra! h
    have div := dvd_trans (pow_dvd_pow (p : V) (show 2*δ+2*b₀+1 ≤ t+b₀ from h)) ret
    rw [pow_succ] at div
    obtain ⟨z, hz⟩ := div
    rw [mul_assoc] at hz
    have h1 : (1 : V) = (p : V) * z :=
      mul_left_cancel₀ (pow_ne_zero (2*δ+2*b₀) hn) (by rw [mul_one]; exact hz)
    exact hu ⟨⟨(p : V), z, h1.symm, by rw [mul_comm]; exact h1.symm⟩, rfl⟩
  change δ ≤ Nat.log p D.natAbs at hδ
  omega

#print axioms weighted_copy_bound24
end Q473Plus.Effect.RankTables
