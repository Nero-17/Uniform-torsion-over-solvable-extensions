import Q473.Main.ColemanBounds
import Q473.Main.Uniformisation
import Q473.Division.ClosedComplete
import Q473.PolarBridge.FineUniformisation
import Q473.CountBridge.ProjectivePresentation
import Q473.Division.SplittingFactors
import Q473.CountBridge.WeakLangTarget
import Q473.DepthBridge.QuotientDimension

noncomputable section
namespace Q473.Main
open AlgebraicGeometry CategoryTheory
open Q473.Variety Q473.Division Q473.PolarBridge Q473.ModelBridge
open Q473.DepthBridge Q473.PrimeBridge Q473.CountBridge Q473.Height

theorem torsion_bounds_from_weak_lang
    {g d : ℕ} (hg : 0 < g)
    (lang : WeakLang)
    (analytic : GeometricUniformisation)
    (level : SymplecticUniformisation) (opposite : OppositeOrderJZ) (add : GeneralTypeAddition)
    (piece : ∀ (k : Type) [Field k] [NumberField k], IntegralOpenInput k)
    (power : ∀ (k : Type) [Field k] [NumberField k], AbramovichInput k)
    (spread : ∀ (k : Type) [Field k] [NumberField k], DominantSpreading k)
    (isogenies : IsogenyDecomposition)
    (jz : ∀ j : Member g d, JordanZassenhaus.{1} (MemberOrder j) (Fin (2*g)))
    (productJZ : ProductJordanZassenhaus)
    (quotients : FiniteSubgroupQuotients) :
    FieldPrimeClaim g d ∧ ∀ h, FieldCardinalityClaim g d h := by
  have comparison := analytic_from_geometric_uniformisation analytic
  have moduli := fixed_moduli_from_projective_models
    (fineLevelModels_of_symplectic_uniformisation level opposite) add piece power spread
  have c : IntegralComparison := comparison.1.integral
  exact torsion_bounds_of_coleman
    (coleman_base_all lang.projective moduli c.actions)
    (coleman_geometric_all lang.projective moduli c.actions hg)
    comparison isogenies jz productJZ
    (finite_quotients_of_comparison quotients (fun A => c.complex A))

theorem theorems_from_projective_geometry
    {g d : ℕ} (hg : 0 < g)
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData))
    (analytic : GeometricUniformisation)
    (level : SymplecticUniformisation) (opposite : OppositeOrderJZ) (add : GeneralTypeAddition)
    (piece : ∀ (k : Type) [Field k] [NumberField k], IntegralOpenInput k)
    (power : ∀ (k : Type) [Field k] [NumberField k], AbramovichInput k)
    (spread : ∀ (k : Type) [Field k] [NumberField k], DominantSpreading k)
    (serre : ProjectiveHyperplaneTheorems)
    (isogenies : IsogenyDecomposition)
    (jz : ∀ j : Member g d, JordanZassenhaus.{1} (MemberOrder j) (Fin (2*g)))
    (productJZ : ProductJordanZassenhaus)
    (quotients : FiniteSubgroupQuotients)
    (simple : ∀ (K : Type) [Field K] [NumberField K], SimpleQuasiInverse (AlgebraicClosure K))
    (hw : ∀ (K : Type) [Field K] [NumberField K], WeilDualityOver K)
    (lombardo : ℕ → ℕ → ℕ)
    (cm : ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
      LombardoFixed K p lombardo) :
    WeakLang ∧ ProductColeman ∧
    (∀ n D : ℕ, 0 < n → ∃ s : Set (FixedDimension n D), s.Finite ∧
      ∀ i : FixedDimension n D, ∃ j ∈ s,
        Nonempty (↥(geometricEndRing i.val.variety) ≃+* ↥(geometricEndRing j.val.variety))) ∧
    FieldPrimeClaim g d ∧ (∀ h, FieldCardinalityClaim g d h) ∧ DivisionClaim g d := by
  have comparison := analytic_from_geometric_uniformisation analytic
  have c : IntegralComparison := comparison.1.integral
  exact uniformity_from_uniform_analytic hg external comparison
    (fineLevelModels_of_symplectic_uniformisation level opposite) add piece power spread
    homogeneousModels serre isogenies jz productJZ
    (finite_quotients_of_comparison quotients (fun A => c.complex A))
    (fun {K} _ _ A => poincareSplitting_of_factors A (comparison.1 K).2 (isogenies A) (simple K))
    (fun A => closedSubgroupVariety A) hw lombardo cm

end Q473.Main
