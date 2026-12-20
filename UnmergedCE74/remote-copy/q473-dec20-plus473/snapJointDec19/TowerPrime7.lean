import Q473Plus.Effect.CatalogOutput

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank

def towerPrimeSet (C : ℕ → ℕ → ℕ) (D g d : ℕ) : Finset ℕ :=
  (Finset.range (primeCutoff C D g d + 1)).filter Nat.Prime

theorem towerPrimeSet_spec {C : ℕ → ℕ → ℕ} {D g d p : ℕ} :
    p ∈ towerPrimeSet C D g d ↔ p.Prime ∧ p ≤ primeCutoff C D g d := by
  simp only [towerPrimeSet, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, and_comm]

/-- Section 7 uses no primary-depth or fixed-layer bound. -/
theorem towerPrime7 {g d D : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ a b, ∀ j : ProductEntry (2*a) b, ∃ k ≤ rank a b,
      ∃ E : Coordinates (1 : productOrder j) k, regularCoefficients E ∈ tables a b k)
    (estimate : ∀ k s, EuclideanVolumeEstimate k s)
    (disc : ∀ j : Member g d, memberDiscriminant analytic j ≤ D)
    (i : Member g d) (p : ℕ) (hp : p.Prime)
    (outside : p ∉ towerPrimeSet (catalogDegree rank tables) D g d)
    (x : i.variety.fieldPoints (solvableClosure i.K)) (hx : p • x = 0) : x = 0 := by
  have ps : Supported g d (primeCutoff (catalogDegree rank tables) D g d) := by
    let b := d*((2*g)^2 * ((2*g)^2).factorial)
    apply effective_prime_support analytic ss poincare quotients
      (rank (2*g^2) b) (tables (2*g^2) b) ?_ (fun k _ => estimate k) disc
    rw [show 2*g*g = 2*g^2 by ring]
    exact coverage _ _
  apply i.variety.toGeometric_injective (solvableClosure i.K)
  rw [map_zero]
  by_contra nz
  have mem := (i.variety.toGeometric_mem_torsionOver_iff _ x).mpr ⟨p,hp.pos,hx⟩
  obtain ⟨h,fix⟩ := solvable_fixes_point i.variety _ (i.variety.point_stabilizer_isOpen _) mem
  exact outside (towerPrimeSet_spec.mpr
    ⟨hp, ps i p hp _ nz (by rw [← map_nsmul,hx,map_zero]) h fix⟩)

end Q473Plus.Effect.RankTables
