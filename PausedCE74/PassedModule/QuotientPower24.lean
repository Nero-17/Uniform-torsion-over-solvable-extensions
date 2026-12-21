import DiscPower24
import QuotientActionDisc24

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open CornerTransport Q473Plus.Lie.Nearby Q473Plus.Lie.Primes Matrix

theorem weighted_quotient_power24 {n r k : ℕ} {d : Fin n → ℕ}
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
    ∀ p a : ℕ, p.Prime →
      ∀ A : Fin k → Matrix (Fin r) (Fin r) (ZMod (p^a)),
      (∀ j h, A j *ᵥ (fun i => (e h i : ZMod (p^a))) =
        (fun i => (e (τ (x j) h) i : ZMod (p^a)))) →
      (integralTraceGram12 A).det = 0 →
      (p : ℤ)^a ∣ D ∧ p^a ≤ D.natAbs ∧ a ≤ Nat.log p D.natAbs := by
  intro D p a hp A hA hz
  rw [quotient_action_disc24 p a τ e x A hA] at hz
  have hd : (p : ℤ)^a ∣ D := by
    simpa only [Nat.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  exact ⟨hd, (weighted_disc_power24 ρ m hm P Q hPQ hQP act U V inv b τ e x same).2 p hp a hd⟩

end Q473Plus.Effect.RankTables
