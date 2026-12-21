import SandFrame09
import Mathlib.LinearAlgebra.Matrix.Trace

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open CornerTransport Q473Plus.Lie.Nearby Matrix

theorem integral_trace12 {n : ℕ} (q : ℕ) (X Y : Matrix (Fin n) (Fin n) ℤ) :
    ((Int.castRingHom (ZMod q)).mapMatrix X).trace = (X.trace : ZMod q) ∧
    ((Int.castRingHom (ZMod q)).mapMatrix X *
      (Int.castRingHom (ZMod q)).mapMatrix Y).trace = ((X * Y).trace : ZMod q) := by
  have tr (M : Matrix (Fin n) (Fin n) ℤ) :
      ((Int.castRingHom (ZMod q)).mapMatrix M).trace = (M.trace : ZMod q) := by
    simp [Matrix.trace, Matrix.diag, Int.cast_sum]
  exact ⟨tr X, by rw [← map_mul]; exact tr (X * Y)⟩

theorem betti_integral_trace12 {n p k : ℕ} {R H : Type} [Ring R] [AddCommGroup H]
    (ρ : R →+* Module.End ℤ H) (b : H ≃ₗ[ℤ] (Fin n → ℤ)) (x y : R) :
    ((Int.castRingHom (ZMod (p^k))).mapMatrix (matrixAction ρ b x)).trace =
      ((matrixAction ρ b x).trace : ZMod (p^k)) ∧
    ((Int.castRingHom (ZMod (p^k))).mapMatrix (matrixAction ρ b x) *
      (Int.castRingHom (ZMod (p^k))).mapMatrix (matrixAction ρ b y)).trace =
      ((matrixAction ρ b x * matrixAction ρ b y).trace : ZMod (p^k)) :=
  integral_trace12 (p^k) _ _

#print axioms betti_integral_trace12
end Q473Plus.Effect.RankTables
