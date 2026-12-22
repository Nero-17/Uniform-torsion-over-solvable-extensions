import Q473Plus.ChartRigidity
import Q473Plus.Effect.CubeTorsion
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

open UniformBombieriLang.UniformPoints.PointBounds

theorem claims_of_orders {g d B : ℕ} {bounds : ℕ → ℕ}
    (orders : ∀ i : Member g d,
      (∀ x : i.variety.fieldPoints (solvableClosure i.K), 0 < addOrderOf x →
        ∀ p : ℕ, p.Prime → p ∣ addOrderOf x → p ≤ B) ∧
      ∀ h, Finite ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ∧
        Nat.card ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ≤ bounds h) :
    PrimeClaim g d ∧ ∀ h, CardinalityClaim g d h := by
  classical
  constructor
  · apply geometric_of_field_prime
    refine ⟨(Finset.range (B+1)).filter Nat.Prime,fun p hp => (Finset.mem_filter.mp hp).2,?_⟩
    intro K _ _ A hg hd hcm p hp outside x hx
    by_contra nx
    haveI : Fact p.Prime := ⟨hp⟩
    have eq := addOrderOf_eq_prime hx nx
    have le := (orders ⟨K,A,hg,hd,hcm⟩).1 x (eq.symm ▸ hp.pos) p hp (dvd_of_eq eq.symm)
    exact outside (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le le),hp⟩)
  · intro h
    apply geometric_of_field_card
    refine ⟨bounds h,?_⟩
    intro K _ _ A hg hd hcm
    exact (orders ⟨K,A,hg,hd,hcm⟩).2 h

theorem marked_rigidity {g d : ℕ} (levi : LeviReference) (white : WhiteheadReference) (mb : SectionTheorem)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)

    (count : ℕ → ℕ → ℕ)
    (positive : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        markedHomology W.variety (count W.variety.dim b))
    (cube : CubeMinimaReference)
    (ref : ∀ p : ℕ, [Fact p.Prime] → FreeLieReferences p)
    (lang : Uniform)
    (charts : ∀ q : ℕ, ∀ [Fact q.Prime], ResidueChartFamily g d q analytic) :
    FilteredFiniteness g d := by
  let theory := decomposition_of_references levi white
  let rank := fourthRank (fun m _ => 4*m^2)
  let tables := fourthTables (metricTables count)
  let families := fun a b => cornerCatalog (rank a b) (tables a b)
  let ranks := fun a b => (families a b).sup Sigma.fst
  let slices := fun a b => tableSlice (families a b)
  let D := catalogDisc (ranks g (d * 3 ^ ((2*g)^4))) (2*g) (slices g (d * 3 ^ ((2*g)^4)))
  let C := catalogDegree (fun a b => ranks (2*a) b) (fun a b => slices (2*a) b)
  have claims := claims_of_orders (g := g) (d := d) (B := Q473Plus.Lie.primeCutoff C D g d)
    (bounds := layerBound theory mb C D g d) (fun i => by
      have out := cube_torsion levi white mb analytic ss poincare quotients count positive cube ref i
      exact ⟨out.1,fun h => ⟨(out.2 h).1,(out.2 h).2.1⟩⟩)
  exact rigidity_of_integral_types claims.1 claims.2 (fun q _ => (charts q).integral lang)

end Q473Plus.Effect.RankTables
