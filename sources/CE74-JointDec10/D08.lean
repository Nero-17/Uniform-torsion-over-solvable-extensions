import ExactJoinEnd19Applications

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge Q473.Rank
open Q473.PolarBridge Q473.Polar Coleman CornerTransport Q473Plus.Lie Q473Plus.Lie.Primes Matrix
open Q473.Division Q473.GroupTheory

set_option maxHeartbeats 5000000 in
theorem d08_chosen_homology {g d : ℕ} {count : ℕ → ℕ → ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (cube : CubeMinimaReference) (quotients : FiniteEtaleQuotients)
    (p : ℕ) [Fact p.Prime]
    (arith : End19Models count (2*(2*g^2)) (d*p^(2*(2*g)^2)))
    (k : ℕ) (hk : 0 < k) (i : Member g d) (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 2*g) :
    let comparison := (analytic_from_geometric_uniformisation analytic).1
    let ρ := chosenHomology comparison (g := g) (d := d)
    let T := chosenTorus comparison (g := g) (d := d)
    let b := fun j => homologyCoordinates (T j).rank
    letI : ∀ j : Member g d, Module.Free ℤ (MemberOrder j) :=
      fun j => (endomorphismOrder_free_finite (ρ j) (T j).faithful).1
    letI : ∀ j : Member g d, Module.Finite ℤ (MemberOrder j) :=
      fun j => (endomorphismOrder_free_finite (ρ j) (T j).faithful).2
    let A := end19Tables count (2*(2*g^2)) (d*p^(2*(2*g)^2))
    Nearby.Sandwich (Set.range (linComb (basisMatrices ρ b i) :
      (Fin (Module.finrank ℤ (MemberOrder i)) → ℤ_[p]) → Mat (2*g) p))
      (principalTwo p (2*g) (LayerCoordinates.representation (Gal i.K)
        (torusFamily ρ T i p (b i))).range)
      (p : ℤ_[p]) k (Nat.log p (candidateBound (A.sup Sigma.fst) (2*g^2) (tableSlice A))) r := by
  intro comparison ρ T b A
  haveI : ∀ j : Member g d, Module.Free ℤ (MemberOrder j) :=
    fun j => (endomorphismOrder_free_finite (ρ j) (T j).faithful).1
  haveI : ∀ j : Member g d, Module.Finite ℤ (MemberOrder j) :=
    fun j => (endomorphismOrder_free_finite (ρ j) (T j).faithful).2
  let c : IntegralComparison := comparison.integral
  exact end19_sandwich ρ T b analytic ss cube
    (finite_quotients_of_comparison (quotients_of_finite_etale quotients)
      (fun X => c.complex X)) p arith k hk i r hr hr'

end Q473Plus.Effect.RankTables
