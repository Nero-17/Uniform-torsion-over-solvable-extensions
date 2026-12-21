import IntegralTrace12

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open CornerTransport Q473Plus.Lie.Nearby Matrix

variable {n : ℕ} {R H : Type} [Ring R] [AddCommGroup H]
    (q : ℕ) (ρ : R →+* Module.End ℤ H) (b : H ≃ₗ[ℤ] (Fin n → ℤ))

theorem integral_action24 (x : R) (h : H) :
    ((Int.castRingHom (ZMod q)).mapMatrix (matrixAction ρ b x)) *ᵥ
      (fun i => (b h i : ZMod q)) = (fun i => (b (ρ x h) i : ZMod q)) := by
  funext i
  have hi := congrArg (Int.castRingHom (ZMod q)) (congrFun (matrixAction_mulVec ρ b x h) i)
  simpa [Matrix.mulVec, dotProduct, Int.cast_sum] using hi

theorem integral_action_congr24 (x : R) (h k : H)
    (same : (fun i => (b h i : ZMod q)) = (fun i => (b k i : ZMod q))) :
    (fun i => (b (ρ x h) i : ZMod q)) = (fun i => (b (ρ x k) i : ZMod q)) := by
  rw [← integral_action24 q ρ b x h, ← integral_action24 q ρ b x k, same]

end Q473Plus.Effect.RankTables
