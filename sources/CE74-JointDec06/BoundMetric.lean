import ExactJoinTerminal19GreenbergMetric
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank

theorem terminal19_greenberg_metric_interval {g d : ℕ} (levi : LeviReference) (white : WhiteheadReference)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)

    (count : ℕ → ℕ → ℕ)
    (positive : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        ∃ (k : ℕ) (_ : k ≤ 4*W.variety.dim^2)
          (pair : ↥(groundOrder W.variety) →+ ↥(groundOrder W.variety) →+ ℤ)
          (v : Fin k → ↥(groundOrder W.variety)) (len : ↥(groundOrder W.variety) → ℝ),
          (∀ x, pair x x = 0 → x = 0) ∧
          (∀ x, ∃ n : ℤ, n ≠ 0 ∧ ∃ c : Fin k → ℤ, n • x = ∑ i, c i • v i) ∧
          (∀ c : Fin k → ℤ, (∑ i, c i • v i) = 0 → c = 0) ∧
          (∀ x, 0 ≤ len x) ∧ (∀ x y, |(pair x y : ℝ)| ≤ len x * len y) ∧
          (∀ x y, len (x*y) ≤ len x * len y) ∧
          (∀ i, len (v i) ≤ Coleman.shortCap W.variety.dim (count W.variety.dim b)))
    (had : ∀ k r, ∀ w : Fin r → MetricSpaceOf k (EuclideanSpace ℝ (Fin r)),
        Real.sqrt |(Matrix.gram ℝ w).det| ≤ ∏ i, ‖w i‖)
    (mink : ∀ k r, MinkowskiSecondCube r (MetricSpaceOf k (EuclideanSpace ℝ (Fin r))))
    (ref : ∀ p : ℕ, [Fact p.Prime] → FreeLieReferences p)
    (H : ℕ) :
    ∃ B : ℕ, ∀ i : Member g d, ∀ h : ℕ, h ≤ H →
      Finite ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ∧
      Nat.card ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ≤ B := by
    let rank := fourthRank (fun m _ => 4*m^2)
    let tables := fourthTables (metricTables count)
    let families := fun a b => cornerCatalog (rank a b) (tables a b)
    let ranks := fun a b => (families a b).sup Sigma.fst
    let slices := fun a b => tableSlice (families a b)
    let D := catalogDisc (ranks g (d * 3 ^ ((2*g)^4))) (2*g) (slices g (d * 3 ^ ((2*g)^4)))
    let C := catalogDegree (fun a b => ranks (2*a) b) (fun a b => slices (2*a) b)
    let bound := greenberg_layerBound (decomposition_of_references levi white) C D g d
    refine ⟨(Finset.range (H+1)).sup bound, ?_⟩
    intro i h hh
    have step := (terminal19_greenberg_metric_torsion levi white analytic ss poincare
      quotients count positive had mink ref i).2 h
    exact ⟨step.1, Nat.le_trans step.2.1
      (Finset.le_sup (f := bound) (Finset.mem_range.mpr (Nat.lt_succ_of_le hh)))⟩

#print axioms terminal19_greenberg_metric_interval
end Q473Plus.Effect.RankTables
