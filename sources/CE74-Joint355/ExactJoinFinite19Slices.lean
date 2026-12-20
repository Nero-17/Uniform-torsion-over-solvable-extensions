import Q473Plus.Effect.TwoSlices
import Q473Plus.Effect.CatalogPrimeSet

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie CornerTransport
open Q473.Division Q473.GroupTheory Q473.Rank

def twoSlicePrimeSet (g d : ℕ) (rank : ℕ → ℕ → ℕ)
    (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s)) : Finset ℕ :=
  let families := fun a b => cornerCatalog (rank a b) (tables a b)
  let ranks := fun a b => (families a b).sup Sigma.fst
  let slices := fun a b => tableSlice (families a b)
  let D := catalogDisc (ranks g (d * 3 ^ ((2*g)^4))) (2*g) (slices g (d * 3 ^ ((2*g)^4)))
  let C := catalogDegree (fun a b => ranks (2*a) b) (fun a b => slices (2*a) b)
  exceptionalPrimes (primeCutoff C D g d)

theorem two_slice_prime_vanishing {g d : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (ambient : ∀ a b, ((a = 2*(2*g^2) ∧ b = d*((2*g)^2 * ((2*g)^2).factorial)) ∨
        (a = g ∧ b = d * 3 ^ ((2*g)^4))) → ∀ j : ProductEntry a b,
      ∃ (B : AbelianVariety j.K) (P : BinaryProduct j.variety B)
        (W : FinitePower P.variety 4) (k : ℕ), k ≤ rank a b ∧
        ∃ D : Coordinates (1 : groundOrder W.variety) k,
          regularCoefficients D ∈ tables a b k ∧ (tableTrace (regularCoefficients D)).det ≠ 0)
    (cube : CubeMinimaReference) :
    let S := twoSlicePrimeSet g d rank tables
    (∀ p ∈ S, Nat.Prime p) ∧
    ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K),
      A.dim = g → Module.finrank ℚ K ≤ d → NoGeometricCMFactor A →
      ∀ p : ℕ, p.Prime → p ∉ S →
        ∀ x : A.fieldPoints (solvableClosure K), p • x = 0 → x = 0 :=
  prime_vanishing_of_orders (g := g) (d := d)
    (two_slice_prime_order analytic ss poincare quotients rank tables ambient cube)

#print axioms two_slice_prime_vanishing
end Q473Plus.Effect.RankTables
