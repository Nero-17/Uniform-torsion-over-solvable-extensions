import TowerPrimeLayer
import TowerPrime7
import TowerTorsion9
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank

theorem towerCatalogLayer {g d D : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ a b, ∀ j : ProductEntry (2*a) b, ∃ k ≤ rank a b,
      ∃ E : Coordinates (1 : productOrder j) k, regularCoefficients E ∈ tables a b k)
    (estimate : ∀ k s, EuclideanVolumeEstimate k s)
    (disc : ∀ j : Member g d, memberDiscriminant analytic j ≤ D)
    (i : Member g d) {A : Type*} [AddCommGroup A]
    (f : A →+ i.variety.fieldPoints (solvableClosure i.K)) (inj : Function.Injective f)
    (e : ℕ → ℕ) (tors : ∀ x : A, 0 < addOrderOf x)
    (depth : ∀ p ∈ towerPrimeSet (catalogDegree rank tables) D g d, Nat.Prime p → ∀ k : ℕ, ∀ y : A, addOrderOf y = p^k → k ≤ e p)
    (kernel : ∀ n : ℕ, 0 < n → (∀ x : A, n • x = 0) → Finite A ∧ Nat.card A ≤ n^(2*g)) :
    Finite A ∧ Nat.card A ≤ ∏ p ∈ towerPrimeSet (catalogDegree rank tables) D g d, p^(2*g*e p) := by
  exact towerPrimeLayer i f inj
    (towerPrime7 analytic ss poincare quotients rank tables coverage estimate disc i)
    e tors depth kernel
end Q473Plus.Effect.RankTables
