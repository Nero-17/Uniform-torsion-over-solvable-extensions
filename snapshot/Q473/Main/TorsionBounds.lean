import Q473.Main.GeometricInputs

noncomputable section
namespace Q473.Main
open AlgebraicGeometry CategoryTheory
open Q473.Variety Q473.Division Q473.PolarBridge Q473.ModelBridge
open Q473.DepthBridge Q473.PrimeBridge Q473.CountBridge Q473.Height

/-- Sections 2–6 produce both bounds and prime support, before any of the
division-field arguments of Section 7. -/
theorem bounds_of_fixed_moduli
    {g d : ℕ} (hg : 0 < g)
    {target : ∀ (T Z : Scheme.{0}), (Z ⟶ T) → Prop} (moduli : FixedModuliFor target)
    (lang : LangFor target)
    {H : Member g d → Type} [∀ i, AddCommGroup (H i)]
    [∀ i, Module.Free ℤ (H i)] [∀ i, Module.Finite ℤ (H i)]
    (ρ : ∀ i : Member g d, MemberOrder i →+* Module.End ℤ (H i))
    (faithful : ∀ i, Function.Injective (ρ i))
    (rank : ∀ i, Module.finrank ℤ (H i) = 2*g)
    (jz : ∀ j : Member g d, JordanZassenhaus.{1} (MemberOrder j) (Fin (2*g)))
    (decomp : ∀ i : Member g d, SplitHomology i.variety
      (fun a : MemberOrder i => matrixAction (ρ i) (homologyCoordinates (rank i)) a))
    (E : ∀ (i : Member g d) (p : ℕ) [Fact p.Prime],
      (H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) → LayerCoordinates p (Fin (2*g)) i.variety.Points)
    (actions : IntegralProductActions)
    (productJZ : ProductJordanZassenhaus)
    (quotients : IndividualQuotients ρ (familyRepresentation (fun i => memberEndGroup i) E))
    (comparison : ComplexComparison g d) :
    (∃ B, Supported g d B) ∧ FieldPrimeClaim g d ∧ ∀ h, FieldCardinalityClaim g d h := by
  obtain ⟨k, hk, hnf, Y, y, u, good, models, split, powers, data⟩ :=
    moduli g (endDegree g d) hg
  let : Field k := hk
  let : NumberField k := hnf
  have catalog := coleman_base_all lang moduli actions
  have allLevels := tateAllLevels_of_individual ρ
    (familyRepresentation (fun i => memberEndGroup i) E) faithful rank actions
    catalog productJZ quotients
  let D : Presentations y (16*g) u g d := fun i F hF hdeg =>
    Classical.choice (data i.K i.variety i.dimension F hF hdeg)
  let : ∀ i : Member g d, Module.Free ℤ (MemberOrder i) :=
    fun i => (endomorphismOrder_free_finite (ρ i) (faithful i)).1
  let : ∀ i : Member g d, Module.Finite ℤ (MemberOrder i) :=
    fun i => (endomorphismOrder_free_finite (ρ i) (faithful i)).2
  obtain ⟨s, hs, cover⟩ := finite_geometric_orders y models.eligible (split.stratifications powers)
    lang D ρ faithful rank
  let b := fun i => homologyCoordinates (rank i)
  obtain ⟨hB, hp, ht⟩ := both_of_layer_coordinates ρ
    (fun i => memberEndGroup i) E b s hs cover (fun i _ => jz i)
    (member_regular ρ b decomp) allLevels comparison
  exact ⟨hB, fieldPrimeClaim_of_primeClaim hp,
    fun h => fieldCardinalityClaim_of_cardinalityClaim (ht h)⟩

theorem torsion_bounds_from_geometry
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
    (quotients : HasFiniteQuotients) :
    FieldPrimeClaim g d ∧ ∀ h, FieldCardinalityClaim g d h := by
  have hl : LangFor ProjectiveGeneralTypeTarget := langFor_projective_general_type external models serre
  have moduli := fixed_moduli_from_projective_models level add piece power spread
  have c : IntegralComparison := analytic.1.integral
  have simple := analytic_decomposition_of_isogenies analytic.1 isogenies
    (betti_realization_of_uniform_analytic analytic) g d
  have result := bounds_of_fixed_moduli hg moduli hl (chosenHomology analytic.1)
    (fun i => (chosenTorus analytic.1 i).faithful) (fun i => (chosenTorus analytic.1 i).rank)
    jz (fun i => (simple i).split)
    (torusFamily (chosenHomology analytic.1) (chosenTorus analytic.1))
    c.actions productJZ
    (individual_of_products (chosenHomology analytic.1) (chosenTorus analytic.1)
      (products_of_comparison c) quotients (fun A => c.complex A))
    (fun i => c.complex i.variety)
  exact result.2

end Q473.Main
