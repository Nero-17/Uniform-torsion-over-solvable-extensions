import Q473Plus.Effect.EffectivePrime
import Q473Plus.Lie.EffectiveOutput
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank

def catalogDegree (rank : ℕ → ℕ → ℕ)
    (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s)) (g d : ℕ) :=
  candidateBound (rank g d) g (tables g d)

theorem catalog_output {g d D : ℕ} (theory : ∀ r, Decomposition r) (mb : SectionTheorem)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ a b, ∀ j : ProductEntry (2*a) b, ∃ k ≤ rank a b,
      ∃ E : Coordinates (1 : productOrder j) k, regularCoefficients E ∈ tables a b k)
    (estimate : ∀ k s, EuclideanVolumeEstimate k s)
    (disc : ∀ j : Member g d, memberDiscriminant analytic j ≤ D)
    (localBound : ∀ h p, p.Prime → p ≤ primeCutoff (catalogDegree rank tables) D g d →
      Primary g d p h (Grid.Model.primaryExponent theory mb (catalogDegree rank tables) D g d h p))
    (i : Member g d) :
    (∀ p : ℕ, p.Prime → primeCutoff (catalogDegree rank tables) D g d < p →
      ∀ x : i.variety.fieldPoints (solvableClosure i.K), p • x = 0 → x = 0) ∧
    ∀ h, Finite ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ∧
      Nat.card ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ≤
        layerBound theory mb (catalogDegree rank tables) D g d h ∧
      layerBound theory mb (catalogDegree rank tables) D g d h ≤
        2^(growthCoefficient theory mb (catalogDegree rank tables) D g d * 2^h) := by
  refine effective_output theory mb _ D g d analytic ?_ localBound i
  let b := d*((2*g)^2 * ((2*g)^2).factorial)
  apply effective_prime_support analytic ss poincare quotients
    (rank (2*g^2) b) (tables (2*g^2) b) ?_ (fun k _ => estimate k) disc
  rw [show 2*g*g = 2*g^2 by ring]
  exact coverage _ _
end Q473Plus.Effect.RankTables
