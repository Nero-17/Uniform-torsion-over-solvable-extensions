import Q473Plus.Effect.CatalogPrime
import Q473Plus.Effect.CatalogOutput
import Q473Plus.Lie.GridPrimary
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank

theorem catalog_grid {g d : ℕ} (theory : ∀ r, Decomposition r) (mb : SectionTheorem)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ a b, ∀ j : ProductEntry a b, ∃ k ≤ rank a b,
      ∃ E : Coordinates (1 : productOrder j) k, regularCoefficients E ∈ tables a b k)
    (estimate : ∀ k s, EuclideanVolumeEstimate k s)
    (ref : ∀ p : ℕ, [Fact p.Prime] → FreeLieReferences p)
    (i : Member g d) :
    let D := catalogDisc (rank g (d * 3 ^ ((2*g)^4))) (2*g) (tables g (d * 3 ^ ((2*g)^4)))
    let C := catalogDegree (fun a b => rank (2*a) b) (fun a b => tables (2*a) b)
    (∀ p : ℕ, [Fact p.Prime] → p ≤ primeCutoff C D g d →
      ∃ (E : ∀ j : Member g d, LayerCoordinates p (Fin (2*g)) j.variety.Points)
        (S : Member g d → Set (Mat (2*g) p)),
        (∀ j, ∀ r, 1 ≤ r → r ≤ 2*g → Nearby.Sandwich (S j)
          (principalTwo p (2*g) (LayerCoordinates.representation (Gal j.K) (E j)).range)
          (p : ℤ_[p]) (primaryDepth C D g d p)
          (Nat.log p (C (2*g^2) (d*p^(2*(2*g)^2)))) r) ∧
        (∀ j, ∀ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
          FiniteDimensional ℚ_[p] L → Module.finrank ℚ_[p] L ≤ 2*g →
          ∀ O : LocalIntegers p L, Nonempty (Nearby.SplitFrame O (S j) (Nat.log p D)))) →
    (∀ p : ℕ, p.Prime → primeCutoff C D g d < p →
      ∀ x : i.variety.fieldPoints (solvableClosure i.K), p • x = 0 → x = 0) ∧
    ∀ h, Finite ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ∧
      Nat.card ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ≤
        layerBound theory mb C D g d h ∧
      layerBound theory mb C D g d h ≤
        2^(growthCoefficient theory mb C D g d * 2^h) := by
  intro D C models
  apply effective_output theory mb C D g d analytic _ _ i
  · apply catalog_prime_support analytic ss poincare quotients
    · rw [show 2*g*g = 2*g^2 by ring]
      exact coverage _ _
    · exact coverage _ _
    · exact fun k _ => estimate k
  · intro h p hp bound
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨E,S,sand,frame⟩ := models p bound
    exact grid_primary theory mb C D h (ref p) E S sand frame
end Q473Plus.Effect.RankTables
