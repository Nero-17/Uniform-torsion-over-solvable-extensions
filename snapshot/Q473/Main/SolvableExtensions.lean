import Q473.Main.LevelGeometry
import Q473.Variety.Analytic

noncomputable section
namespace Q473.Main
open AlgebraicGeometry CategoryTheory
open Q473.Variety Q473.Division Q473.PolarBridge Q473.ModelBridge
open Q473.DepthBridge Q473.PrimeBridge Q473.CountBridge Q473.Height

def ComplexComparisonAll : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ A : AbelianVariety K, AnalyticUniformisation A) ∧
    ∀ B : AbelianVariety (AlgebraicClosure K), AnalyticUniformisation B

theorem ComplexComparisonAll.integral (h : ComplexComparisonAll) : IntegralComparison :=
  fun {K} _ _ A => ((h K).1 A).integral

theorem ComplexComparisonAll.cm (h : ComplexComparisonAll) : ComplexCM := by
  intro K _ _ B _
  obtain ⟨ι, e, _⟩ := (h K).2 B
  exact ⟨ι, ⟨e⟩⟩

theorem uniform_torsion_over_solvable_extensions
    {g d : ℕ} (hg : 0 < g)
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData))
    (level : LevelGeometry) (add : GeneralTypeAddition)
    (piece : ∀ (k : Type) [Field k] [NumberField k], PointPieceInput k)
    (power : ∀ (k : Type) [Field k] [NumberField k], AbramovichInput k)
    (spread : ∀ (k : Type) [Field k] [NumberField k], SpreadInput k)
    (comparison : ComplexComparisonAll)
    (simple : SimpleComparison comparison.integral g d)
    (jz : ∀ j : Member g d, JordanZassenhaus.{1} (MemberOrder j) (Fin (2*g)))
    (productJZ : ProductJordanZassenhaus)
    (products : ProductGeometry) (quotients : HasFiniteQuotients)
    (hs : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), PoincareSplitting A)
    (hd : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), StableCMImageModel A)
    (hw : ∀ (K : Type) [Field K] [NumberField K], WeilDualityOver K)
    (lombardo : ℕ → ℕ → ℕ)
    (cm : ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
      LombardoFixed K p lombardo) :
    ProductColeman ∧
    (∀ n D : ℕ, 0 < n → ∃ s : Set (FixedDimension n D), s.Finite ∧
      ∀ i : FixedDimension n D, ∃ j ∈ s,
        Nonempty (↥(geometricEndRing i.val.variety) ≃+* ↥(geometricEndRing j.val.variety))) ∧
    FieldPrimeClaim g d ∧ (∀ h, FieldCardinalityClaim g d h) ∧ DivisionClaim g d := by
  have moduli := fixedModuli_of_level_geometry level add piece power spread
  refine ⟨coleman_base_all (langFor_schemeHeight external) moduli (IntegralComparison.actions comparison.integral),
    fun n D hn => coleman_geometric_all (langFor_schemeHeight external) moduli (IntegralComparison.actions comparison.integral) hn, ?_⟩
  refine uniformity_of_torus hg moduli external comparison.integral simple jz productJZ ?_
    comparison.cm hs hd hw lombardo cm
  exact individual_of_products (betti comparison.integral) (bettiTorus comparison.integral)
    products quotients (fun A => IntegralComparison.complex comparison.integral A)

end Q473.Main
