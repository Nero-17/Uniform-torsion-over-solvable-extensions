import Q473Plus.Effect.CubeTorsion
import Q473Plus.Effect.CubeFixed
import Q473Plus.Effect.UniformCount
import Q473Plus.Effect.CubePrimary
import Q473.Variety.FieldStatements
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
theorem fixed_of_models {g d : ℕ} (levi : LeviReference) (white : WhiteheadReference) (mb : SectionTheorem)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)

    (count : ℕ → ℕ → ℕ)
    (eligible : ∀ {K : Type} [Field K], AbelianVariety K → ℕ → Prop)
    (models : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
          eligible W.variety b)
    (perDimension : ∀ m b : ℕ, ∀ {K : Type} [Field K]
      (A : AbelianVariety K), A.dim = m → eligible A b → markedHomology A (count m b))
    (cube : CubeMinimaReference)
    (p h : ℕ) [Fact p.Prime] (ref : FreeLieReferences p) :
    let theory := decomposition_of_references levi white
    let rank := fourthRank (fun m _ => 4*m^2)
    let tables := fourthTables (metricTables count)
    let families := fun a b => cornerCatalog (rank a b) (tables a b)
    let ranks := fun a b => (families a b).sup Sigma.fst
    let slices := fun a b => tableSlice (families a b)
    let D := catalogDisc (ranks g (d * 3 ^ ((2*g)^4))) (2*g) (slices g (d * 3 ^ ((2*g)^4)))
    let C := catalogDegree (fun a b => ranks (2*a) b) (fun a b => slices (2*a) b)
    ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K),
      A.dim = g → Module.finrank ℚ K ≤ d → NoGeometricCMFactor A →
      ∀ x : ↥(A.fieldTorsion (solvableLayer K h)), ∀ k : ℕ, (p^k) • x = 0 →
      (p ^ (Q473Plus.Lie.Grid.Model.primaryExponent theory mb C D g d h p)) • x = 0 := by
  intro theory rank tables families ranks slices D C K _ _ A dim deg cm x k hx
  have hp := uniform_marked_count count eligible models perDimension
  have H := cube_fixed (g := g) (d := d) levi white mb analytic ss poincare quotients
    count hp cube p h ref A dim deg cm ⟨x,k,hx⟩
  exact congrArg Subtype.val H
theorem joint_of_models {g d : ℕ} (levi : LeviReference) (white : WhiteheadReference) (mb : SectionTheorem)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)

    (count : ℕ → ℕ → ℕ)
    (eligible : ∀ {K : Type} [Field K], AbelianVariety K → ℕ → Prop)
    (models : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
          eligible W.variety b)
    (perDimension : ∀ m b : ℕ, ∀ {K : Type} [Field K]
      (A : AbelianVariety K), A.dim = m → eligible A b → markedHomology A (count m b))
    (cube : CubeMinimaReference)
    (ref : ∀ p : ℕ, [Fact p.Prime] → FreeLieReferences p)
    (i : Member g d) :


    let theory := decomposition_of_references levi white
    let rank := fourthRank (fun m _ => 4*m^2)
    let tables := fourthTables (metricTables count)
    let families := fun a b => cornerCatalog (rank a b) (tables a b)
    let ranks := fun a b => (families a b).sup Sigma.fst
    let slices := fun a b => tableSlice (families a b)
    let D := catalogDisc (ranks g (d * 3 ^ ((2*g)^4))) (2*g) (slices g (d * 3 ^ ((2*g)^4)))
    let C := catalogDegree (fun a b => ranks (2*a) b) (fun a b => slices (2*a) b)
    (∀ p : ℕ, [Fact p.Prime] → ∀ h : ℕ,
      ∀ x : ↥(i.variety.fieldTorsion (solvableLayer i.K h)), ∀ k : ℕ, (p^k) • x = 0 →
      (p ^ (Q473Plus.Lie.Grid.Model.primaryExponent theory mb C D g d h p)) • x = 0) ∧
    (∀ x : i.variety.fieldPoints (solvableClosure i.K), 0 < addOrderOf x →
      ∀ p : ℕ, p.Prime → p ∣ addOrderOf x → p ≤ Q473Plus.Lie.primeCutoff C D g d) ∧
    ∀ h, Finite ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ∧
      Nat.card ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ≤
        layerBound theory mb C D g d h ∧
      layerBound theory mb C D g d h ≤
        2^(growthCoefficient theory mb C D g d * 2^h) := by
  intro theory rank tables families ranks slices D C
  constructor
  · intro p _ h
    rcases i with ⟨K,A,dim,deg,cm⟩
    exact fixed_of_models (g := g) (d := d) levi white mb analytic ss poincare quotients
      count eligible models perDimension cube p h (ref p) A dim deg cm
  · exact cube_torsion levi white mb analytic ss poincare quotients count
      (uniform_marked_count count eligible models perDimension) cube ref i
#print axioms joint_of_models
end Q473Plus.Effect.RankTables
