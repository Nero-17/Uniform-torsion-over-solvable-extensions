import MetricProductEntry
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.PolarBridge CornerTransport Q473.Polar Coleman Matrix
open Q473.Fields Q473Plus.Lie Q473.Division Q473.GroupTheory Q473.Rank

theorem metric_entry_prime {g d : ℕ} (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (count : ℕ → ℕ → ℕ)
    (pp : ∀ {K : Type} [Field K] [NumberField K], AbelianVariety K → Prop)
    (zarhin : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), 0 < A.dim →
      ∃ (B : AbelianVariety K) (_ : B.dim = A.dim) (P : BinaryProduct A B)
        (W : FinitePower P.variety 4), pp W.variety)
    (cover : ∀ a b, ∀ t : ProductEntry (8*a) b, 0 < t.variety.dim →
      pp t.variety → fixedTableCoverage t.variety count b)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (cube : CubeMinimaReference) :
    let S := twoSlicePrimeSet g d (fourthRank (fun m _ => 4*m^2)) (fourthTables (metricTables count))
    (∀ p ∈ S, Nat.Prime p) ∧
    ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K),
      A.dim = g → Module.finrank ℚ K ≤ d → NoGeometricCMFactor A →
      ∀ p : ℕ, p.Prime → p ∉ S →
        ∀ x : A.fieldPoints (solvableClosure K), p • x = 0 → x = 0 :=
  two_slice_prime_vanishing (g := g) (d := d) analytic ss poincare quotients
    (fourthRank (fun m _ => 4*m^2)) (fourthTables (metricTables count))
    (fun a b _ j => metric_product_entry analytic ss count pp zarhin cover a b j) cube
#print axioms metric_entry_prime
end Q473Plus.Effect.RankTables
