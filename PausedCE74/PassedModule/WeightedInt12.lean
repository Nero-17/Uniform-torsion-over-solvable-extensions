import WeightedGram12
import IntegralDisc12

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open CornerTransport Q473Plus.Lie.Nearby Q473Plus.Lie.Primes Matrix

theorem weighted_int12 {n r k : ℕ} {d : Fin n → ℕ}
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
    (integralTraceGram12 (fun i => matrixAction τ e (x i))).det ≠ 0 := by
  have nz := (weighted_gram12 ρ m hm P Q hPQ hQP act U V inv b).2
  let X := fun i => matrixAction τ e (x i)
  have he : (integralTraceGram12 X).map (Int.castRingHom ℂ) =
      Matrix.of fun i j => ((U * ρ (b i) * V) * (U * ρ (b j) * V)).trace := by
    ext i j
    rw [Matrix.of_apply, ← same i, ← same j, ← map_mul]
    change (Int.castRingHom ℂ) ((X i * X j).trace) =
      ((Int.castRingHom ℂ).mapMatrix (X i * X j)).trace
    simp [Matrix.trace, Matrix.diag, Int.cast_sum]
  intro hz
  apply nz
  rw [← he]
  refine ((Int.castRingHom ℂ).map_det (integralTraceGram12 X)).symm.trans ?_
  change (Int.castRingHom ℂ) ((integralTraceGram12 (fun i => matrixAction τ e (x i))).det) = 0
  rw [hz, map_zero]

end Q473Plus.Effect.RankTables


