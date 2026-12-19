import Q473.Main.GeometricTheorems
import Q473.ModelBridge.BettiBasis
import Q473.ModelBridge.GroundAmbient
import Q473.ModelBridge.GroundFactors

noncomputable section
namespace Q473.Main
open AlgebraicGeometry CategoryTheory
open Q473.Variety Q473.Division Q473.PolarBridge Q473.ModelBridge
open Q473.DepthBridge Q473.PrimeBridge Q473.CountBridge Q473.Height

/-- Geometric isogenies, independent of a Betti basis. -/
def IsogenyDecomposition : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K),
    ∀ P : PullbackModel A (geometricSpec K).hom, Nonempty (IsogenyFactors A P.variety)

/-- Betti comparison on each variety at a fixed complex embedding. The
matrix is specified by its action on all complex points of the torus. -/
def BettiRealization : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (P : PullbackModel A (geometricSpec K).hom) (s : IsogenyFactors A P.variety)
    (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2*A.dim) → Additive Circle)),
    (letI := A.analyticTopology ι
     Continuous e ∧ Continuous e.symm) →
    ∀ M : ↥(geometricEndRing A) → Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℤ,
    (∀ a : ↥(geometricEndRing A), ∀ u : GeometricEndFamily A,
      u.app (geometricSpec K) (𝟙 _) = a.val →
      ∀ x : A.ComplexPoints ι, ∀ i, e (u.complex ι x) i = ∑ j, M a i j • e x j) →
      ∃ H : RationalHomology (AlgebraicClosure K), Nonempty (BettiComparisonData P s H M)

theorem analytic_decomposition_of_isogenies
    (comparison : ComplexComparisonAll) (isogenies : IsogenyDecomposition)
    (bettiH : BettiRealization) (g d : ℕ) :
    AnalyticDecomposition comparison g d := by
  intro i
  obtain ⟨P⟩ := exists_pullback_model i.variety (geometricSpec i.K).hom
  obtain ⟨s⟩ := isogenies i.variety P
  let T := chosenTorus comparison i
  let ρ := chosenHomology comparison i
  obtain ⟨H, ⟨t⟩⟩ := bettiH i.variety P s T.embedding T.torus
    (chosenTorus_continuous comparison i)
    (fun a => matrixAction ρ T.basis a)
    (fun a u hu => analyticBettiTorus_complex i ((comparison i.K).1 i.variety) a u hu)
  exact poincare_of_betti_basis T.basis (homologyCoordinates T.rank) P s H ρ t


theorem uniformity_from_geometric_theorems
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
    (isogenies : IsogenyDecomposition) (bettiH : BettiRealization)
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
  exact theorems_from_geometric_inputs hg external level add piece power spread models serre
    comparison (analytic_decomposition_of_isogenies comparison isogenies bettiH g d)
    jz productJZ quotients hs hd hw lombardo cm

/-- The comparison and the auxiliary tori are needed only for number
fields and their algebraic closures. -/
def UniformAnalyticInput : Prop :=
  ComplexComparisonAll ∧
    ∀ {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ),
      Nonempty (GroundTori ι)

theorem betti_realization_of_uniform_analytic
    (analytic : UniformAnalyticInput) : BettiRealization := by
  intro K _ _ A P s ι e he M hM
  obtain ⟨T⟩ := analytic.2 ι
  obtain ⟨E, hE⟩ := ambient_of_ground_tori P T e he M hM
  choose F hF using fun b => factor_of_ground_tori T (s.X b)
  exact ⟨T.homology, ⟨⟨E, F, hE, hF⟩⟩⟩

theorem uniformity_from_uniform_analytic
    {g d : ℕ} (hg : 0 < g)
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData))
    (analytic : UniformAnalyticInput)
    (level : FineLevelModels) (add : GeneralTypeAddition)
    (piece : ∀ (k : Type) [Field k] [NumberField k], IntegralOpenInput k)
    (power : ∀ (k : Type) [Field k] [NumberField k], AbramovichInput k)
    (spread : ∀ (k : Type) [Field k] [NumberField k], DominantSpreading k)
    (models : HomogeneousModels)
    (serre : ProjectiveHyperplaneTheorems)
    (isogenies : IsogenyDecomposition)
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
  exact uniformity_from_geometric_theorems hg external level add piece power spread models serre
    analytic.1 isogenies (betti_realization_of_uniform_analytic analytic)
    jz productJZ quotients hs hd hw lombardo cm

end Q473.Main


