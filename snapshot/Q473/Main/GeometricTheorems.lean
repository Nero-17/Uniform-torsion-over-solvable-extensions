import Q473.Division.StableDescent
import Q473.Main.FineLevel
import Q473.DepthBridge.ActualProducts
import Q473.ModelBridge.AnalyticBetti
import Q473.CountBridge.SchemeHeightGeometry

noncomputable section
namespace Q473.Main
open AlgebraicGeometry CategoryTheory
open Q473.Variety Q473.Division Q473.PolarBridge Q473.ModelBridge
open Q473.DepthBridge Q473.PrimeBridge Q473.CountBridge Q473.Height

variable {g d : ℕ}

def chosenHomology (comparison : ComplexComparisonAll) (i : Member g d) :=
  analyticBetti i ((comparison i.K).1 i.variety)

def chosenTorus (comparison : ComplexComparisonAll) (i : Member g d) :
    TorusAction i (chosenHomology comparison i) :=
  analyticBettiTorus i ((comparison i.K).1 i.variety)

theorem chosenTorus_continuous (comparison : ComplexComparisonAll) (i : Member g d) :
    let T := chosenTorus comparison i
    letI := i.variety.analyticTopology T.embedding
    Continuous T.torus ∧ Continuous T.torus.symm :=
  analyticBettiTorus_continuous i ((comparison i.K).1 i.variety)

def AnalyticDecomposition (comparison : ComplexComparisonAll) (g d : ℕ) : Prop :=
  ∀ i : Member g d, PoincareData i.variety (fun a : MemberOrder i =>
    matrixAction (chosenHomology comparison i)
      (homologyCoordinates (chosenTorus comparison i).rank) a)

theorem theorems_from_geometric_inputs
    {g d : ℕ} (hg : 0 < g)
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData))
    (level : FineLevelModels) (add : GeneralTypeAddition)
    (piece : ∀ (k : Type) [Field k] [NumberField k], IntegralOpenInput k)
    (power : ∀ (k : Type) [Field k] [NumberField k], AbramovichInput k)
    (spread : ∀ (k : Type) [Field k] [NumberField k], DominantSpreading k)
    (models : HomogeneousModels)
    (serre : ProjectiveHyperplaneTheorems)
    (comparison : ComplexComparisonAll)
    (simple : AnalyticDecomposition comparison g d)
    (jz : ∀ j : Member g d, JordanZassenhaus.{1} (MemberOrder j) (Fin (2*g)))
    (productJZ : ProductJordanZassenhaus)
    (quotients : HasFiniteQuotients)
    (hs : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), PoincareSplitting A)
    (hd : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), ClosedSubgroupVariety A)
    (hw : ∀ (K : Type) [Field K] [NumberField K], WeilDualityOver K)
    (lombardo : ℕ → ℕ → ℕ)
    (cm : ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
      LombardoFixed K p lombardo) :
    WeakLang ∧ ProductColeman ∧
    (∀ n D : ℕ, 0 < n → ∃ s : Set (FixedDimension n D), s.Finite ∧
      ∀ i : FixedDimension n D, ∃ j ∈ s,
        Nonempty (↥(geometricEndRing i.val.variety) ≃+* ↥(geometricEndRing j.val.variety))) ∧
    FieldPrimeClaim g d ∧ (∀ h, FieldCardinalityClaim g d h) ∧ DivisionClaim g d := by
  have hl : LangFor ProjectiveGeneralTypeTarget := langFor_projective_general_type external models serre
  have moduli := fixed_moduli_from_projective_models level add piece power spread
  have c : IntegralComparison := comparison.integral
  refine ⟨weakLang_of_hilbert external models serre,
    coleman_base_all hl moduli c.actions,
    fun n D hn => coleman_geometric_all hl moduli c.actions hn, ?_⟩
  have geometry {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) :
      Nonempty (GeometricInputs A) := by
    obtain ⟨ι, ⟨e⟩⟩ := c.complex A
    obtain ⟨f, hf⟩ := c.actions A
    exact geometricInputs_of_endomorphisms A ι e (comparison.cm K) f hf (by simp) (hs A)
      (stableCMImageModel_of_closedSubgroup A comparison (hs A) (hd A))
  refine uniformity_of_fixed_moduli hg moduli hl (chosenHomology comparison)
    (fun i => (chosenTorus comparison i).faithful) (fun i => (chosenTorus comparison i).rank)
    jz (fun i => (simple i).split)
    (torusFamily (chosenHomology comparison) (chosenTorus comparison))
    c.actions productJZ ?_ lombardo
    (fun A _ _ => Classical.choice (geometry A)) ?_ cm
  · exact individual_of_products (chosenHomology comparison) (chosenTorus comparison)
      (products_of_comparison c) quotients (fun A => c.complex A)
  · intro K _ _ A _ _ p hp
    exact imagePairings_of_weil A _ (hw K) p

end Q473.Main
