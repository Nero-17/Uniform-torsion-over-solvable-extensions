import Q473Plus.Effect.FaithfulGram
import Q473Plus.Lie.IntrinsicSupport

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Division Q473.GroupTheory Q473.Rank Q473Plus.Lie.Primes CornerTransport

noncomputable def memberDiscriminant {g d : ℕ} (analytic : GeometricUniformisation)
    (j : Member g d) : ℕ := by
  let comparison := (analytic_from_geometric_uniformisation analytic).1
  let r := chosenHomology comparison (g := g) (d := d)
  let T := chosenTorus comparison (g := g) (d := d)
  letI : ∀ i : Member g d, Module.Free ℤ (MemberOrder i) :=
    fun i => (endomorphismOrder_free_finite (r i) (T i).faithful).1
  letI : ∀ i : Member g d, Module.Finite ℤ (MemberOrder i) :=
    fun i => (endomorphismOrder_free_finite (r i) (T i).faithful).2
  let A := basisMatrices r (fun a => homologyCoordinates (T a).rank) j
  exact (Matrix.of fun s t => (A s * A t).trace).det.natAbs

theorem effective_prime_support {g d D : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (rankCap : ℕ) (catalog : (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ j : ProductEntry (2*(2*g*g)) (d*((2*g)^2 * ((2*g)^2).factorial)),
      ∃ k ≤ rankCap, ∃ E : Coordinates (1 : productOrder j) k,
        regularCoefficients E ∈ catalog k)
    (estimate : ∀ k ≤ rankCap, ∀ s, EuclideanVolumeEstimate k s)
    (disc : ∀ j : Member g d, memberDiscriminant analytic j ≤ D) :
    Supported g d (max (candidateBound rankCap (2*g^2) catalog) (max D (2*g+1))) := by
  let uniform := analytic_from_geometric_uniformisation analytic
  let c : IntegralComparison := uniform.1.integral
  let r := chosenHomology uniform.1 (g := g) (d := d)
  let T := chosenTorus uniform.1 (g := g) (d := d)
  letI : ∀ i : Member g d, Module.Free ℤ (MemberOrder i) :=
    fun i => (endomorphismOrder_free_finite (r i) (T i).faithful).1
  letI : ∀ i : Member g d, Module.Finite ℤ (MemberOrder i) :=
    fun i => (endomorphismOrder_free_finite (r i) (T i).faithful).2
  refine ground_intrinsic_catalog_support uniform.1
    (finite_quotients_of_comparison (quotients_of_finite_etale quotients) (fun A => c.complex A))
    ss rankCap catalog coverage estimate ?_ ?_
  · exact analytic_decomposition_of_isogenies uniform.1
      (isogenyDecomposition_of_geometric analytic
        (fun K _ _ => simpleQuasiInverse (AlgebraicClosure K))
        (geometricIsogenyDecomposition poincare))
      (betti_realization_of_uniform_analytic uniform) g d
  · intro j
    exact ⟨member_gram_ne_zero j uniform.1 ss,disc j⟩

end Q473Plus.Effect.RankTables
