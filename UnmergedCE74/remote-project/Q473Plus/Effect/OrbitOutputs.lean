import Q473Plus.Effect.OrbitUniform
import Q473Plus.Effect.ColemanCatalog
import Q473Plus.Effect.BothIsogenies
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
theorem uniform_orbit_outputs {R k : Type} [Encodable R] [Field k]
    (c : R → k) (one : R) (p : ℕ → ℕ)
    (valid : ∀ m, Query R (Fin (p m)))
    (orbit : ∀ m, Query R (Fin (p m) ⊕ Fin (p m)))
    (decideSentence : Query R Empty → Bool)
    (correct : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω],
      ∀ q, decideSentence q = true ↔ Query.holds c q (Empty.elim : Empty → Ω))
    (witness : ∀ m, ∃ D, Query.checkOrbit decideSentence one (valid m) (orbit m) D = true)
    (models : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4)
        (ι : k →+* AlgebraicClosure j.K)
        (test : Query R Empty → Bool)
        (_ : ∀ q, test q = true ↔ Query.holds (ι ∘ c) q (Empty.elim : Empty → AlgebraicClosure j.K))
        (h : ∃ D, Query.checkOrbit test one (valid W.variety.dim) (orbit W.variety.dim) D = true),
        markedHomology W.variety (presentationBound one
          (Query.checkOrbit test one (valid W.variety.dim) (orbit W.variety.dim)) h W.variety.dim b))
    (levi : LeviReference) (white : WhiteheadReference) (mb : SectionTheorem)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (cube : CubeMinimaReference)
    (ref : ∀ p : ℕ, [Fact p.Prime] → FreeLieReferences p)
    (g d : ℕ) :
    let count := uniformPresentationCount one p
      (fun m => Query.checkOrbit decideSentence one (valid m) (orbit m)) witness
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
  intro count
  have pos := orbit_uniform_positive c one p valid orbit decideSentence correct witness models
  refine ⟨coleman_catalog analytic ss count pos cube, ?_, ?_⟩
  · intro K _ _ milne hd A B P ha hb f hf hfin
    exact marked_isogeny_both ss analytic cube count pos milne hd P ha hb f hf
  · exact cube_torsion levi white mb analytic ss poincare quotients count pos cube ref

end Q473Plus.Effect.RankTables
