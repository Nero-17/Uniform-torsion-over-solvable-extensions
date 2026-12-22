import Q473Plus.Effect.DimensionOutputs
import Q473Plus.Effect.FiniteCongruence
import Q473Plus.MatrixCoverFamily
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

open Q473Plus.Effect.Atlas

theorem dimension_rigidity {R k : ℕ → Type} [∀ m, Encodable (R m)] [∀ m, Field (k m)]
    (c : ∀ m, R m → k m) (one : ∀ m, R m) (p : ℕ → ℕ)
    (valid : ∀ m, Query (R m) (Fin (p m)))
    (orbit : ∀ m, Query (R m) (Fin (p m) ⊕ Fin (p m)))
    (decideSentence : ∀ m, Query (R m) Empty → Bool)
    (correct : ∀ m (Ω : Type) [Field Ω] [Algebra (k m) Ω] [IsAlgClosed Ω],
      ∀ q, decideSentence m q = true ↔ Query.holds (c m) q (Empty.elim : Empty → Ω))
    (models : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4)
        (ι : k W.variety.dim →+* AlgebraicClosure j.K)
        (test : Query (R W.variety.dim) Empty → Bool)
        (_ : ∀ q, test q = true ↔ Query.holds (ι ∘ c W.variety.dim) q (Empty.elim : Empty → AlgebraicClosure j.K))
        (h : ∃ D, Query.checkOrbit test (one W.variety.dim) (valid W.variety.dim) (orbit W.variety.dim) D = true),
        markedHomology W.variety (presentationBound (one W.variety.dim)
          (Query.checkOrbit test (one W.variety.dim) (valid W.variety.dim) (orbit W.variety.dim)) h W.variety.dim b)) 
    (samples : ∀ n : ℕ, 0 < n → ∃ a b, ∃ j : ProductEntry a b, j.variety.dim = n)
    (levi : LeviReference) (white : WhiteheadReference) (mb : SectionTheorem)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (cube : CubeMinimaReference)
    (ref : ∀ p : ℕ, [Fact p.Prime] → FreeLieReferences p)
    (lang : Uniform) (g d : ℕ) :
    let count := dimensionCount c one p valid orbit decideSentence correct models samples
  let rank := fourthRank (fun m _ => 4*m^2)
  let tables := fourthTables (metricTables count)
  let families := fun a b => cornerCatalog (rank a b) (tables a b)
  let ranks := fun a b => (families a b).sup Sigma.fst
  let slices := fun a b => tableSlice (families a b)
  let D := catalogDisc (ranks g (d * 3 ^ ((2*g)^4))) (2*g) (slices g (d * 3 ^ ((2*g)^4)))
  let C := catalogDegree (fun a b => ranks (2*a) b) (fun a b => slices (2*a) b)
  (∀ q : ℕ, ∀ [Fact q.Prime], q ≤ Q473Plus.Lie.primeCutoff C D g d →
    MatrixCoverFamily g d q analytic) → FilteredFiniteness g d := by
  intro count rank tables families ranks slices D C charts
  exact finite_congruence_rigidity levi white mb analytic ss poincare quotients count
    (dimension_positive c one p valid orbit decideSentence correct models samples) cube ref lang
    (fun q _ hq => (charts q hq).toCongruence)

end Q473Plus.Effect.RankTables
