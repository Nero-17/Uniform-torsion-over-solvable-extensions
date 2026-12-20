import ExactJoinTerminal19PowerCM
import ExactJoinTerminal19PowerPoints
import ExactJoinTerminal19GreenbergCubeMaximum
import Q473.DepthBridge.BinaryMaps
import ExactJoinTerminal19GreenbergCube
import ExactJoinTerminal19GreenbergMaximum
import ExactJoinTerminal19GreenbergSharedHomology
import Q473Plus.Effect.HomologyTorsion
import Q473Plus.Effect.CubeVolume
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank


open Q473.Polar Coleman Matrix
theorem terminal19_greenberg_power_maximum {g d : ℕ} (levi : LeviReference) (white : WhiteheadReference) 
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)

    (count : ℕ → ℕ → ℕ)
    (positive : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        markedHomology W.variety (count W.variety.dim b))
    (cube : CubeMinimaReference)
    (ref : ∀ p : ℕ, [Fact p.Prime] → FreeLieReferences p)
    (hg : 0 < g) (hd : 0 < d) (A : AbelianVariety ℚ)
    (dim : A.dim = 1) (cm : NoGeometricCMFactor A)
    (base : ∀ σ : Gal ℚ, ∀ z : A.Points, (2 : ℕ) • z = 0 → σ • z = z)
    (h : ℕ) :
    let theory := decomposition_of_references levi white
    let rank := fourthRank (fun m _ => 4*m^2)
    let tables := fourthTables (metricTables count)
    let families := fun a b => cornerCatalog (rank a b) (tables a b)
    let ranks := fun a b => (families a b).sup Sigma.fst
    let slices := fun a b => tableSlice (families a b)
    let D := catalogDisc (ranks g (d * 3 ^ ((2*g)^4))) (2*g) (slices g (d * 3 ^ ((2*g)^4)))
    let C := catalogDegree (fun a b => ranks (2*a) b) (fun a b => slices (2*a) b)
    ∃ j : Member g d,
      2 ^ (2*g*2^h) ≤ Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h)) ∧
      Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h)) ≤
        2^(greenberg_growthCoefficient theory C D g d * 2^h) ∧
      ∀ k : Member g d, Nat.card ↥(k.variety.fieldTorsion (solvableLayer k.K h)) ≤
        Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h)) := by
  have uniform := analytic_from_geometric_uniformisation analytic
  let c : IntegralComparison := uniform.1.integral
  obtain ⟨P⟩ := finitePower_of_binary A (fun B =>
    binaryProduct_of_comparison A B (fun X => c.complex X)) g hg
  let i : Member g d := { K := ℚ, variety := P.variety
                          dimension := by rw [P.dim, dim, mul_one]
                          degree := by rw [Module.finrank_self]; exact hd
                          nonCM := terminal19_power_nonCM P cm }
  obtain ⟨e⟩ := terminal19_power_embedding analytic A dim P base h
  exact terminal19_greenberg_cube_maximum levi white analytic ss poincare quotients
    count positive cube ref i h e
#print axioms terminal19_greenberg_power_maximum
end Q473Plus.Effect.RankTables
