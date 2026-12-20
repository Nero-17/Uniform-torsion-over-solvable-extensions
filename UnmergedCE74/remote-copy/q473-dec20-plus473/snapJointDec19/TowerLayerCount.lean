import TowerLayerMap
import TowerPrime7
import TowerTorsion9
import Q473Plus.Effect.CatalogOutput

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank

theorem tower_layers_count {g d D : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ a b, ∀ j : ProductEntry (2*a) b, ∃ k ≤ rank a b,
      ∃ E : Coordinates (1 : productOrder j) k, regularCoefficients E ∈ tables a b k)
    (estimate : ∀ k s, EuclideanVolumeEstimate k s)
    (disc : ∀ j : Member g d, memberDiscriminant analytic j ≤ D)
    (i : Member g d)
    (h : ℕ) (e : ℕ → ℕ)
    (depth : ∀ p ∈ towerPrimeSet (catalogDegree rank tables) D g d, Nat.Prime p →
      ∀ k : ℕ, ∀ y : ↥(i.variety.fieldTorsion (solvableLayer i.K h)),
        addOrderOf y = p^k → k ≤ e p) :
    Finite ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ∧
    Nat.card ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ≤
      ∏ p ∈ towerPrimeSet (catalogDegree rank tables) D g d, p^(2*i.variety.dim*e p) := by
  refine Q473Plus.TowerTorsion9.count _ e i.variety.dim (towerLayerMap_order_pos i h)
    ?_ depth ?_ (fun p hp => (towerPrimeSet_spec.mp hp).1)
  · intro p hp y hy
    by_contra outside
    have kill : p • y = 0 := by rw [← hy, addOrderOf_nsmul_eq_zero]
    have vanish := towerPrime7 analytic ss poincare quotients rank tables coverage
      estimate disc i p hp outside (towerLayerMap i h y) (by rw [← map_nsmul, kill, map_zero])
    have yz := towerLayerMap_injective i h (vanish.trans (map_zero (towerLayerMap i h)).symm)
    rw [yz, addOrderOf_zero] at hy
    exact hp.ne_one hy.symm
  · intro n hn killed
    obtain ⟨ι, u, _⟩ := ((analytic_from_geometric_uniformisation analytic).1 i.K).1 i.variety
    obtain ⟨fin, size⟩ := i.variety.division_card_eq ι u n hn
    let f := (i.variety.toGeometric (solvableClosure i.K)).comp (towerLayerMap i h)
    have inj : Function.Injective f :=
      (i.variety.toGeometric_injective (solvableClosure i.K)).comp (towerLayerMap_injective i h)
    let j : ↥(i.variety.fieldTorsion (solvableLayer i.K h)) → ↥(division i.variety.Points n) :=
      fun x => ⟨f x, by change n • f x = 0; rw [← map_nsmul, killed, map_zero]⟩
    have embed : Function.Injective j := fun x y eq => inj (congrArg Subtype.val eq)
    letI : Finite ↥(division i.variety.Points n) := fin
    exact ⟨Finite.of_injective j embed, (Nat.card_le_card_of_injective j embed).trans_eq size⟩

end Q473Plus.Effect.RankTables
