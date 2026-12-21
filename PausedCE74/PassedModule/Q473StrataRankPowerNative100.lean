import Q473StrataProdPowerNative100
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem rankProdBoundNative100 (ds : List ℕ) (M n : ℕ)
    (rank : ℕ → ℕ) (hd : ∀ d ∈ ds, d ≤ M) (hM : 1 ≤ M)
    (hr : ∀ i ≤ ds.length, rank i + i ≤ rank 0) :
    ds.prod * n ≤ M ^ rank 0 * n := by
  have hl : ds.length ≤ rank 0 :=
    (Nat.le_add_left _ _).trans (hr ds.length le_rfl)
  exact Nat.mul_le_mul_right n
    ((prodBoundNative100 ds M hd).trans (Nat.pow_le_pow_right hM hl))
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
