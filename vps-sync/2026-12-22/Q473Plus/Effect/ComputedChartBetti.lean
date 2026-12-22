import Q473Plus.Effect.StdGotzmannTheta
import Q473Plus.Effect.EquationChartBetti
open CategoryTheory AlgebraicGeometry Q473.DepthBridge.GeometricDescent
open Q473Plus.Effect.Atlas UniformBombieriLang.BirationalTypes UniformBombieriLang.UniformPoints.PointBounds
open scoped TensorProduct
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge
namespace Q473Plus.Effect.RankTables
open MvPolynomial
open Q473.Polar Module Q473Plus.Effect.Coleman Q473.Variety Matrix
open scoped Matrix.Norms.Frobenius
variable {E R V : Type} [Ring E] [StarRing E] [Ring R]
    [Algebra ℚ R] [StarRing R]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V]
open StandardChart
set_option maxHeartbeats 1500000 in
def computed_chart_betti [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] {d : ℕ}
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) (hm : 0 < A.dim)
    (B : BinaryProduct A A) (P : BinaryProduct B.variety B.variety)
    (analytic : GeometricUniformisation) (factor : MilneGeometricFactor P.variety)
    (identify : E ≃+* ↥(geometricEndRing P.variety))
    {D₀ : Type} [AddCommGroup D₀] (μ : P.variety.Points →+ D₀) (injμ : Function.Injective μ)
    (dual : ↥(geometricEndRing P.variety) → D₀ →+ D₀)
    (adjμ : ∀ f x, dual (identify f) (μ x) = μ ((identify (star f)).val x))
    (F : WeilFamily P.variety identify)
    (count : Count) (decideSentence : Query ℕ Empty → Bool)
    (correct : ∀ (Ω : Type) [Field Ω] [Algebra (AlgebraicClosure ℚ) Ω] [IsAlgClosed Ω],
      ∀ q, decideSentence q = true ↔ Query.holds (levelCoefficient A.dim) q (Empty.elim : Empty → Ω))
    (heField : Module.finrank ℚ K ≤ d)
    (gx : PersistenceInput (AlgebraicClosure K) (embeddingRank A.dim) (gotzmannX A.dim)
      (hilbertX A.dim (gotzmannX A.dim)) (hilbertX A.dim))
    (gg : PersistenceInput (AlgebraicClosure K) (graphWidth A.dim) (gotzmannG A.dim)
      (hilbertG A.dim (gotzmannG A.dim)) (hilbertG A.dim))  :=
  equation_chart_betti (R := R) (V := V) A hm B P analytic factor identify μ injμ dual adjμ F count
    decideSentence correct heField (gotzmannX A.dim) (gotzmannG A.dim) (max 1 (gotzmannD A.dim)) gx gg
end Q473Plus.Effect.RankTables
