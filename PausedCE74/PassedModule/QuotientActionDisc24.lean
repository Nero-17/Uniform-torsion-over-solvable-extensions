import IntegralAction24
import IntegralDisc12

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open CornerTransport Q473Plus.Lie.Nearby Matrix

theorem quotient_action_disc24 {n d : ℕ} (p k : ℕ)
    {R H : Type} [Ring R] [AddCommGroup H]
    (ρ : R →+* Module.End ℤ H) (b : H ≃ₗ[ℤ] (Fin n → ℤ)) (x : Fin d → R)
    (A : Fin d → Matrix (Fin n) (Fin n) (ZMod (p^k)))
    (act : ∀ j h, A j *ᵥ (fun i => (b h i : ZMod (p^k))) =
      (fun i => (b (ρ (x j) h) i : ZMod (p^k)))) :
    (integralTraceGram12 A).det =
      ((integralTraceGram12 (fun j => matrixAction ρ b (x j))).det : ZMod (p^k)) := by
  have eq : A = fun j => (Int.castRingHom (ZMod (p^k))).mapMatrix
      (matrixAction ρ b (x j)) := by
    funext j
    ext i l
    have col := fun h => (act j h).trans (integral_action24 (p^k) ρ b (x j) h).symm
    have entry := congrFun (col (b.symm (fun t => if t = l then 1 else 0))) i
    simpa [Matrix.mulVec, dotProduct, mul_ite] using entry
  rw [eq]
  exact integral_disc12 (p^k) (fun j => matrixAction ρ b (x j))

end Q473Plus.Effect.RankTables
