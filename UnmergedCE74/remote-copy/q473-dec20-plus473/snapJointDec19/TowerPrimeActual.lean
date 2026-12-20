import TowerPrime7

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank

theorem towerPrimeActual {g d D : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ a b, ∀ j : ProductEntry (2*a) b, ∃ k ≤ rank a b,
      ∃ E : Coordinates (1 : productOrder j) k, regularCoefficients E ∈ tables a b k)
    (estimate : ∀ k s, EuclideanVolumeEstimate k s)
    (disc : ∀ j : Member g d, memberDiscriminant analytic j ≤ D)
    (i : Member g d) (x : i.variety.fieldPoints (solvableClosure i.K))
    (finiteOrder : 0 < addOrderOf x) (p : ℕ) (hp : p.Prime)
    (divides : p ∣ addOrderOf x) :
    p ∈ towerPrimeSet (catalogDegree rank tables) D g d := by
  by_contra outside
  obtain ⟨k, hk⟩ := divides
  have killed : p • (k • x) = 0 := by
    rw [← mul_smul, ← hk, addOrderOf_nsmul_eq_zero]
  have zero := towerPrime7 analytic ss poincare quotients rank tables coverage estimate
    disc i p hp outside (k • x) killed
  have dk : addOrderOf x ∣ k := addOrderOf_dvd_iff_nsmul_eq_zero.mpr zero
  have pos : 0 < k := Nat.pos_of_ne_zero (by
    intro h
    simp [hk, h] at finiteOrder)
  have small := Nat.le_of_dvd pos dk
  rw [hk] at small
  exact (Nat.not_lt_of_ge small) (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt pos)

end Q473Plus.Effect.RankTables
