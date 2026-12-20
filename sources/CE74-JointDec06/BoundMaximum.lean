import ExactJoinTerminal19PowerMaximum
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
theorem terminal19_greenberg_power_isGreatest {g d : ℕ} (levi : LeviReference) (white : WhiteheadReference) 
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
    ∃ n : ℕ, IsGreatest (Set.range (fun j : Member g d =>
      Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h)))) n ∧
      2 ^ (2*g*2^h) ≤ n ∧ n ≤ 2^(greenberg_growthCoefficient theory C D g d * 2^h) := by
  obtain ⟨j, lower, upper, greatest⟩ := terminal19_greenberg_power_maximum
    levi white analytic ss poincare quotients count positive cube ref hg hd A dim cm base h
  refine ⟨Nat.card ↥(j.variety.fieldTorsion (solvableLayer j.K h)),
    ⟨⟨j, rfl⟩, ?_⟩, lower, upper⟩
  rintro _ ⟨k, rfl⟩
  exact greatest k
#print axioms terminal19_greenberg_power_isGreatest
end Q473Plus.Effect.RankTables
