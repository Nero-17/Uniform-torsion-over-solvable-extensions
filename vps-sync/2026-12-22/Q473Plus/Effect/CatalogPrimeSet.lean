import Q473Plus.Effect.MarkedPrime
import Q473Plus.Effect.CatalogPrime
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie CornerTransport Q473.Division Q473.GroupTheory Q473.Rank
open Q473.Polar Coleman Matrix

def exceptionalPrimes (B : ℕ) : Finset ℕ :=
  (Finset.range (B+1)).filter Nat.Prime

theorem exceptionalPrimes_spec {B p : ℕ} :
    p ∈ exceptionalPrimes B ↔ p.Prime ∧ p ≤ B := by
  simp [exceptionalPrimes, and_comm]

theorem prime_vanishing_of_orders {g d B : ℕ}
    (orders : ∀ i : Member g d, ∀ x : i.variety.fieldPoints (solvableClosure i.K),
      0 < addOrderOf x → ∀ p : ℕ, p.Prime → p ∣ addOrderOf x → p ≤ B) :
    (∀ p ∈ exceptionalPrimes B, Nat.Prime p) ∧
    ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K),
      A.dim = g → Module.finrank ℚ K ≤ d → NoGeometricCMFactor A →
      ∀ p : ℕ, p.Prime → p ∉ exceptionalPrimes B →
        ∀ x : A.fieldPoints (solvableClosure K), p • x = 0 → x = 0 := by
  refine ⟨fun _ h => (exceptionalPrimes_spec.mp h).1,?_⟩
  intro K _ _ A hg hd hcm p hp outside x hx
  by_contra nx
  have : Fact p.Prime := ⟨hp⟩
  have eq := addOrderOf_eq_prime hx nx
  have le := orders ⟨K,A,hg,hd,hcm⟩ x (eq.symm ▸ hp.pos) p hp (dvd_of_eq eq.symm)
  exact outside (exceptionalPrimes_spec.mpr ⟨hp,le⟩)

def catalogPrimeSet (g rankCap geomCap : ℕ)
    (catalog geomCatalog : (s : ℕ) → Finset (ProductTable s)) : Finset ℕ :=
  exceptionalPrimes (max (candidateBound rankCap (2*g^2) catalog)
    (max (catalogDisc geomCap (2*g) geomCatalog) (2*g+1)))

theorem catalog_prime_vanishing {g d : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (rankCap geomCap : ℕ) (catalog geomCatalog : (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ j : ProductEntry (2*(2*g*g)) (d*((2*g)^2 * ((2*g)^2).factorial)),
      ∃ k ≤ rankCap, ∃ E : Coordinates (1 : productOrder j) k,
        regularCoefficients E ∈ catalog k)
    (geomCoverage : ∀ j : ProductEntry g (d * 3 ^ ((2*g)^4)),
      ∃ k ≤ geomCap, ∃ E : Coordinates (1 : productOrder j) k,
        regularCoefficients E ∈ geomCatalog k)
    (estimate : ∀ k ≤ rankCap, ∀ s, EuclideanVolumeEstimate k s) :
    let S := catalogPrimeSet g rankCap geomCap catalog geomCatalog
    (∀ p ∈ S, Nat.Prime p) ∧
    ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K),
      A.dim = g → Module.finrank ℚ K ≤ d → NoGeometricCMFactor A →
      ∀ p : ℕ, p.Prime → p ∉ S →
        ∀ x : A.fieldPoints (solvableClosure K), p • x = 0 → x = 0 :=
  prime_vanishing_of_orders (supported_to_order
    (catalog_prime_support analytic ss poincare quotients rankCap geomCap catalog geomCatalog
      coverage geomCoverage estimate))

def markedPrimeSet (count : ℕ → ℕ → ℕ) (g d : ℕ) : Finset ℕ :=
    let rank := fourthRank (fun m _ => 4*m^2)
    let tables := fourthTables (metricTables count)
    let families := fun a b => cornerCatalog (rank a b) (tables a b)
    let ranks := fun a b => (families a b).sup Sigma.fst
    let slices := fun a b => tableSlice (families a b)
    let D := catalogDisc (ranks g (d * 3 ^ ((2*g)^4))) (2*g) (slices g (d * 3 ^ ((2*g)^4)))
    let C := catalogDegree (fun a b => ranks (2*a) b) (fun a b => slices (2*a) b)
    exceptionalPrimes (primeCutoff C D g d)

theorem marked_prime_vanishing {g d : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (count : ℕ → ℕ → ℕ)
    (positive : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        markedHomology W.variety (count W.variety.dim b))
    (cube : CubeMinimaReference) :
    let S := markedPrimeSet count g d
    (∀ p ∈ S, Nat.Prime p) ∧
    ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K),
      A.dim = g → Module.finrank ℚ K ≤ d → NoGeometricCMFactor A →
      ∀ p : ℕ, p.Prime → p ∉ S →
        ∀ x : A.fieldPoints (solvableClosure K), p • x = 0 → x = 0 :=
  prime_vanishing_of_orders (marked_prime analytic ss poincare quotients count positive cube)

end Q473Plus.Effect.RankTables
