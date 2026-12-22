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
theorem primary_field_layer {g d p h e : ℕ} (kill : Primary g d p h e)
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (dim : A.dim = g) (deg : Module.finrank ℚ K ≤ d) (cm : NoGeometricCMFactor A)
    (x : primaryPart ↥(A.fieldTorsion (solvableLayer K h)) p) : (p^e) • x = 0 := by
  let i : Member g d := ⟨K,A,dim,deg,cm⟩
  let f := A.fieldTorsionEquiv (solvableLayer K h)
  obtain ⟨k,hk⟩ := x.property
  apply Subtype.ext
  change (p^e) • x.val = 0
  apply f.injective
  rw [map_nsmul,map_zero]
  apply Subtype.ext
  refine kill i k (f x.val).val (derived_fixes_point A _ (f x.val).property) ?_
  have ht : (p^k) • f x.val = 0 := by rw [← map_nsmul,hk,map_zero]
  exact congrArg Subtype.val ht

theorem cube_fixed {g d : ℕ} (levi : LeviReference) (white : WhiteheadReference) (mb : SectionTheorem)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)

    (count : ℕ → ℕ → ℕ)
    (positive : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        markedHomology W.variety (count W.variety.dim b))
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
      ∀ x : primaryPart ↥(A.fieldTorsion (solvableLayer K h)) p,
      (p ^ (Q473Plus.Lie.Grid.Model.primaryExponent theory mb C D g d h p)) • x = 0 := by
  intro theory rank tables families ranks slices D C K _ _ A dim deg cm x
  exact primary_field_layer (cube_primary (g := g) (d := d) levi white mb analytic ss
    poincare quotients count positive cube p h ref) A dim deg cm x
end Q473Plus.Effect.RankTables
