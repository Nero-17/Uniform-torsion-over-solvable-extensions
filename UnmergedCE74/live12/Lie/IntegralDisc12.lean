import IntegralTrace12
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.Limit Q473.Rank
open CornerTransport Q473Plus.Lie.Nearby Matrix

def integralTraceGram12 {n d : ℕ} {S : Type} [CommRing S]
    (X : Fin d → Matrix (Fin n) (Fin n) S) : Matrix (Fin d) (Fin d) S :=
  Matrix.of fun i j => (X i * X j).trace

theorem integral_disc12 {n d : ℕ} (q : ℕ)
    (X : Fin d → Matrix (Fin n) (Fin n) ℤ) :
    (integralTraceGram12 (fun i => (Int.castRingHom (ZMod q)).mapMatrix (X i))).det =
      ((integralTraceGram12 X).det : ZMod q) := by
  have he : integralTraceGram12 (fun i => (Int.castRingHom (ZMod q)).mapMatrix (X i)) =
      (integralTraceGram12 X).map (Int.castRingHom (ZMod q)) := by
    ext i j
    exact (integral_trace12 q (X i) (X j)).2
  rw [he]
  exact ((Int.castRingHom (ZMod q)).map_det (integralTraceGram12 X)).symm

theorem betti_disc_unit12 {n d p : ℕ} [Fact p.Prime]
    {R H : Type} [Ring R] [AddCommGroup H]
    (ρ : R →+* Module.End ℤ H) (b : H ≃ₗ[ℤ] (Fin n → ℤ)) (x : Fin d → R)
    (hp : ¬ (p : ℤ) ∣ (integralTraceGram12 (fun i => matrixAction ρ b (x i))).det) :
    IsUnit (integralTraceGram12 (fun i =>
      (Int.castRingHom (ZMod p)).mapMatrix (matrixAction ρ b (x i)))) := by
  rw [Matrix.isUnit_iff_isUnit_det, integral_disc12 p (fun i => matrixAction ρ b (x i))]
  exact isUnit_iff_ne_zero.mpr fun h => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)

#print axioms betti_disc_unit12
end Q473Plus.Effect.RankTables
