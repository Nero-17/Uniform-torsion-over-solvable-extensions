import ExactJoinTerminal19GreenbergFourth
import Q473Plus.Effect.HomologyTables
import Q473Plus.Effect.VolumeBridge
import Q473Plus.Lie.WhiteheadReference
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
def markedHomology {K : Type} [Field K] (A : AbelianVariety K) (C : ℕ) : Prop :=
  ∃ (R Y : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : FiniteDimensional ℚ R)
    (_ : StarRing R) (_ : Finite Y) (L : Subring R) (_ : ↥(groundOrder A) ≃+* ↥L)
    (f : R →ₐ[ℚ] Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℝ)
    (inj : Function.Injective f) (tr : L →+ ℤ),
    (∀ z ∈ L, star z ∈ L) ∧ Nat.card Y ≤ C ∧
    (∀ x, f (star x) = (f x)ᴴ) ∧ (∀ x : L, (f x.val).trace = (tr x : ℝ)) ∧
    letI := NormedRing.induced R _ f inj
    letI : NormedSpace ℚ R := NormedSpace.induced ℚ R _ f
    ∃ point : L → PolarPrime (Coleman.primeCutoff C) → Y,
      ∀ z : L, ∀ s t : PolarPrime (Coleman.primeCutoff C), point z s = point z t →
      ∃ u : (Fin 4 → R) ≃ₗ[ℚ] (Fin 4 → R),
        (∀ x, u x ∈ fourIntegral L.toAddSubgroup ↔ x ∈ fourIntegral L.toAddSubgroup) ∧
        ∀ x, energy (reblock (polarT t.prime.ne_zero t.a t.c (skew z.val)) (u x)) =
          energy (reblock (polarT s.prime.ne_zero s.a s.c (skew z.val)) x)

theorem terminal19_greenberg_homology_torsion {g d : ℕ} (levi : LeviReference) (white : WhiteheadReference) 
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)

    (count : ℕ → ℕ → ℕ)
    (positive : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        markedHomology W.variety (count W.variety.dim b))
    (had : ∀ k r, ∀ w : Fin r → MetricSpaceOf k (EuclideanSpace ℝ (Fin r)),
        Real.sqrt |(Matrix.gram ℝ w).det| ≤ ∏ i, ‖w i‖)
    (mink : ∀ k r, MinkowskiSecondCube r (MetricSpaceOf k (EuclideanSpace ℝ (Fin r))))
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
    (∀ x : i.variety.fieldPoints (solvableClosure i.K), 0 < addOrderOf x →
      ∀ p : ℕ, p.Prime → p ∣ addOrderOf x → p ≤ Q473Plus.Lie.primeCutoff C D g d) ∧
    ∀ h, Finite ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ∧
      Nat.card ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ≤
        greenberg_layerBound (decomposition_of_references levi white) C D g d h ∧
      greenberg_layerBound (decomposition_of_references levi white) C D g d h ≤
        2^(greenberg_growthCoefficient (decomposition_of_references levi white) C D g d * 2^h) := by




  intro theory rank tables
  apply terminal19_greenberg_fourth_power_torsion levi white analytic ss poincare quotients rank tables _
    (fun k r => volume_of_hadamard_minkowski (had k r) (mink k r)) ref i
  let comparison := (analytic_from_geometric_uniformisation analytic).1
  apply all_metric_tables comparison ss count
  intro a b j hj
  obtain ⟨B,hB,P,W,data⟩ := positive a b j hj
  refine ⟨B,hB,P,W,?_⟩
  have hm : 0 < W.variety.dim := by rw [W.dim,P.dim,hB]; omega
  obtain ⟨R,Y,ringR,algR,finR,starR,finY,L,e,f,inj,tr,hs,hcard,adj,res,point,polar⟩ := data
  exact homology_tables comparison.integral hm L e hs count (d := b) hcard f inj adj tr res point polar
#print axioms terminal19_greenberg_homology_torsion
end Q473Plus.Effect.RankTables

