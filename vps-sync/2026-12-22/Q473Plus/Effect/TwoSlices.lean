import Q473Plus.Effect.SupportedOrder
import Q473Plus.Effect.GroundCornerTables
import Q473Plus.Effect.CubeVolume
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie CornerTransport
open Q473.Division Q473.GroupTheory Q473.Rank

theorem two_slice_prime_order {g d : ℕ}
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (ambient : ∀ a b, ((a = 2*(2*g^2) ∧ b = d*((2*g)^2 * ((2*g)^2).factorial)) ∨ (a = g ∧ b = d * 3 ^ ((2*g)^4))) → ∀ j : ProductEntry a b,
      ∃ (B : AbelianVariety j.K) (P : BinaryProduct j.variety B)
        (W : FinitePower P.variety 4) (k : ℕ), k ≤ rank a b ∧
        ∃ D : Coordinates (1 : groundOrder W.variety) k,
          regularCoefficients D ∈ tables a b k ∧ (tableTrace (regularCoefficients D)).det ≠ 0)
    (cube : CubeMinimaReference) :
    let families := fun a b => cornerCatalog (rank a b) (tables a b)
    let ranks := fun a b => (families a b).sup Sigma.fst
    let slices := fun a b => tableSlice (families a b)
    let D := catalogDisc (ranks g (d * 3 ^ ((2*g)^4))) (2*g) (slices g (d * 3 ^ ((2*g)^4)))
    let C := catalogDegree (fun a b => ranks (2*a) b) (fun a b => slices (2*a) b)
    ∀ i : Member g d, ∀ x : i.variety.fieldPoints (solvableClosure i.K),
      0 < addOrderOf x → ∀ p : ℕ, p.Prime → p ∣ addOrderOf x → p ≤ primeCutoff C D g d := by
  intro families ranks slices D C
  have cov : ∀ a b, ((a = 2*(2*g^2) ∧ b = d*((2*g)^2 * ((2*g)^2).factorial)) ∨ (a = g ∧ b = d * 3 ^ ((2*g)^4))) → ∀ j : ProductEntry a b, ∃ k ≤ ranks a b,
      ∃ E : Coordinates (1 : productOrder j) k, regularCoefficients E ∈ slices a b k := by
    intro a b hab j
    obtain ⟨B,P,W,k,hk,F,mem,nz⟩ := ambient a b hab j
    exact ground_corner_tables j (tables a b) (volume_of_cube cube) W.variety
      ((GroundFactor.left P).trans (GroundFactor.first W)) F hk mem nz
  apply supported_to_order
  apply catalog_prime_support analytic ss poincare quotients
  · rw [show 2*g*g = 2*g^2 by ring]
    exact cov _ _ (.inl ⟨rfl,rfl⟩)
  · exact cov _ _ (.inr ⟨rfl,rfl⟩)
  · exact fun k _ => volume_of_cube cube k
#print axioms two_slice_prime_order
end Q473Plus.Effect.RankTables

