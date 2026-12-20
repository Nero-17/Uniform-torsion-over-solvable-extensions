import ExactJoinEnd19Common
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge Q473.Rank
open Q473.PolarBridge Q473.Polar Coleman CornerTransport Q473Plus.Lie Q473Plus.Lie.Primes Matrix
open Q473.Division Q473.GroupTheory

variable {g d : ℕ} {count : ℕ → ℕ → ℕ}
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000

theorem end19_prime (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (cube : CubeMinimaReference)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (arith : End19Models count (2*(2*g*g)) (d*((2*g)^2 * ((2*g)^2).factorial)))
    (geom : End19Models count g (d * 3 ^ ((2*g)^4))) :
    let A := end19Tables count (2*(2*g*g)) (d*((2*g)^2 * ((2*g)^2).factorial))
    let B := end19Tables count g (d * 3 ^ ((2*g)^4))
    Supported g d (max (candidateBound (A.sup Sigma.fst) (2*g^2) (tableSlice A))
      (max (catalogDisc (B.sup Sigma.fst) (2*g) (tableSlice B)) (2*g+1))) := by
  intro A B
  exact catalog_prime_support analytic ss poincare quotients
    (A.sup Sigma.fst) (B.sup Sigma.fst) (tableSlice A) (tableSlice B)
    (end19_coverage analytic ss cube arith) (end19_coverage analytic ss cube geom)
    (fun k _ => volume_of_cube cube k)

theorem end19_sandwich {H : Member g d → Type} [∀ i, AddCommGroup (H i)]
    [∀ i : Member g d, Module.Free ℤ (MemberOrder i)]
    [∀ i : Member g d, Module.Finite ℤ (MemberOrder i)]
    (ρ : ∀ i : Member g d, MemberOrder i →+* Module.End ℤ (H i))
    (T : ∀ i, TorusAction i (ρ i))
    (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (cube : CubeMinimaReference) (quotients : HasFiniteQuotients)
    (p : ℕ) [Fact p.Prime]
    (arith : End19Models count (2*(2*g^2)) (d*p^(2*(2*g)^2)))
    (k : ℕ) (hk : 0 < k) (i : Member g d) (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 2*g) :
    let A := end19Tables count (2*(2*g^2)) (d*p^(2*(2*g)^2))
    Nearby.Sandwich (Set.range (linComb (basisMatrices ρ b i) :
      (Fin (Module.finrank ℤ (MemberOrder i)) → ℤ_[p]) → Mat (2*g) p))
      (principalTwo p (2*g) (LayerCoordinates.representation (Gal i.K)
        (torusFamily ρ T i p (b i))).range)
      (p : ℤ_[p]) k (Nat.log p (candidateBound (A.sup Sigma.fst) (2*g^2) (tableSlice A))) r := by
  intro A
  exact actual_sandwich ρ T b (analytic_from_geometric_uniformisation analytic).1
    ss quotients p (A.sup Sigma.fst) (tableSlice A) (end19_coverage analytic ss cube arith)
    (fun u _ => volume_of_cube cube u) k hk i r hr hr'

#print axioms end19_prime
#print axioms end19_sandwich
end Q473Plus.Effect.RankTables
