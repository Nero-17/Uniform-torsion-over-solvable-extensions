import Q473Plus.Effect.AcfOutputs
import Q473Plus.Effect.ActiveOutputs
import Q473.DepthBridge.ActualProducts
import Q473.Main.Original
import Q473Plus.Effect.EliminateRoot
import Q473Plus.Effect.SyntaxOutputs
import Q473Plus.Effect.DimensionOutputs
import Q473Plus.Effect.SyntaxBetti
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
open Q473Plus.Effect.Atlas

theorem elliptic_outputs (H : ∀ m, HilbertSyntax m)
    (decideACF : Query ℕ Empty → Bool)
    (decision : ∀ q, decideACF q = true ↔ Query.holds (fun _ : ℕ => (1 : AlgebraicClosure ℚ)) q
        (Empty.elim : Empty → AlgebraicClosure ℚ))
    (elementary : ∀ (Ω : Type) [Field Ω] [Algebra (AlgebraicClosure ℚ) Ω] [IsAlgClosed Ω],
      ∀ (c : ℕ → AlgebraicClosure ℚ) (q : Query ℕ Empty),
      Query.holds c q (Empty.elim : Empty → AlgebraicClosure ℚ) ↔ Query.holds c q (Empty.elim : Empty → Ω))
    (localModels : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4)
        (h : ∃ D, (H W.variety.dim).test (Query.solveLevel decideACF W.variety.dim) D = true),
        markedHomology W.variety (presentationBound 0
          ((H W.variety.dim).test (Query.solveLevel decideACF W.variety.dim)) h W.variety.dim b))
    {F : Type} [Field F] [NumberField F] (E₀ : AbelianVariety F) (dim : E₀.dim = 1)
    (levi : LeviReference) (white : WhiteheadReference) (mb : SectionTheorem)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (cube : CubeMinimaReference)
    (ref : ∀ p : ℕ, [Fact p.Prime] → FreeLieReferences p)
    (g d : ℕ) :
    let samples := samples_from_elliptic E₀ dim
      ((products_of_comparison (analytic_from_geometric_uniformisation analytic).1.integral).power E₀)
    let models := fun a b (j : ProductEntry a b) (hj : 0 < j.variety.dim) =>
      show ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4)
        (ι : AlgebraicClosure ℚ →+* AlgebraicClosure j.K)
        (test : Query ℕ Empty → Bool)
        (_ : ∀ q, test q = true ↔ Query.holds (ι ∘ levelCoefficient W.variety.dim) q
          (Empty.elim : Empty → AlgebraicClosure j.K))
        (h : ∃ D, (H W.variety.dim).test test D = true),
        markedHomology W.variety (presentationBound 0
          ((H W.variety.dim).test test) h W.variety.dim b) from by
        obtain ⟨B,hB,P,W,h,hm⟩ := localModels a b j hj
        obtain ⟨ι,_,_,_,_,_,hq⟩ := level_coefficient_specialize W.variety.dim j.K
          (Query.solveLevel decideACF W.variety.dim) (Query.solveLevel_correct decideACF decision elementary W.variety.dim)
        exact ⟨B,hB,P,W,ι,Query.solveLevel decideACF W.variety.dim,hq (AlgebraicClosure j.K),h,hm⟩
    let count := dimensionCount (R := fun _ => ℕ) (k := fun _ => AlgebraicClosure ℚ)
      levelCoefficient (fun _ => 0) (fun m => markedWidth m (H m).n)
      (fun m => (H m).valid) (fun m => (H m).orbit) (Query.solveLevel decideACF) (Query.solveLevel_correct decideACF decision elementary) models samples
    (∀ j : ProductEntry g d,
    ∃ k ≤ (colemanFamily count g d).sup Sigma.fst,
      ∃ E : Coordinates (1 : productOrder j) k,
        regularCoefficients E ∈ tableSlice (colemanFamily count g d) k ∧
        (tableTrace (regularCoefficients E)).det.natAbs ≤ colemanDisc count g d ∧
        ∀ n, ∀ f : productOrder j →+* Matrix (Fin n) (Fin n) ℤ,
          (Matrix.of fun i l => (f (basisElement E i) * f (basisElement E l)).trace).det.natAbs ≤
            catalogDisc ((colemanFamily count g d).sup Sigma.fst) n
              (tableSlice (colemanFamily count g d))) ∧
    (∀ {K : Type} [Field K] [NumberField K], MilneKInverse K → Module.finrank ℚ K ≤ d →
       ∀ {A B : AbelianVariety K}, BinaryProduct A B → A.dim ≤ g → B.dim ≤ g →
       ∀ f : GroundMap A B, Function.Surjective f.pts → ∀ [Finite f.pts.ker],
    (∃ t : GroundMap A B, Function.Surjective t.pts ∧ Finite t.pts.ker ∧
      Nat.card t.pts.ker ≤ candidateBound (fourthRank (fun m _ => 4*m^2) (2*g) d)
        g (fourthTables (metricTables count) (2*g) d)) ∧
    (∃ t : GroundMap B A, Function.Surjective t.pts ∧ Finite t.pts.ker ∧
      Nat.card t.pts.ker ≤ candidateBound (fourthRank (fun m _ => 4*m^2) (2*g) d)
        g (fourthTables (metricTables count) (2*g) d))) ∧
    ∀ i : Member g d,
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
        layerBound theory mb C D g d h ∧
      layerBound theory mb C D g d h ≤
        2^(growthCoefficient theory mb C D g d * 2^h) := by
  intro samples
  exact acf_outputs H decideACF decision elementary localModels samples
    levi white mb analytic ss poincare quotients cube ref g d
end Q473Plus.Effect.RankTables
