import Q473.Main.Uniformity
import Q473.DepthBridge.ActualFamily
import Q473.DepthBridge.ZeroOrders
import Q473.Division.Section
import Q473.CountBridge.Count
import Q473.PrimeBridge.Both
import Q473.ModelBridge.MemberOpen
import Q473.PolarBridge.Representatives
import Q473.CountBridge.SchemeHeight

noncomputable section
namespace Q473.Main
open AlgebraicGeometry CategoryTheory
open Q473.Variety Q473.Division Q473.PolarBridge Q473.ModelBridge
open Q473.DepthBridge Q473.PrimeBridge Q473.CountBridge Q473.Height

/-- The combined implication with the geometric and arithmetic inputs displayed. -/
theorem uniformity_of_geometric_data
    {g d N u : ℕ} (hg : 0 < g)
    {k : Type} [Field k] [NumberField k] {Y : Scheme.{0}} (y : Y ⟶ ptSpec k)
    {good : VarietyProperty.{0}}
    (models : HasControlledWeilModels y (endDegree g d * levelBound N u) good)
    (split : GeometricSplitting k)
    (powers : FiberPowerInput k good schemeHeightTarget)
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData))
    (D : Presentations y N u g d)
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
    (pres : ProductPresentations)
    (productJZ : ProductJordanZassenhaus)
    (quotients : IndividualQuotients ρ (familyRepresentation (fun i => memberEndGroup i) E))
    (lombardo : ℕ → ℕ → ℕ)
    (geo : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K),
      A.dim = g → Module.finrank ℚ K ≤ d → GeometricInputs A)
    (pairing : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K),
      ∀ (ha : A.dim = g) (hd : Module.finrank ℚ K ≤ d) (p : ℕ) [Fact p.Prime],
      ImagePairings A (geo A ha hd) p)
    (cm : ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
      LombardoFixed K p lombardo) :
    FieldPrimeClaim g d ∧ (∀ h, FieldCardinalityClaim g d h) ∧ DivisionClaim g d := by
  have allLevels := tateAllLevels_of_individual ρ
    (familyRepresentation (fun i => memberEndGroup i) E) faithful rank actions
    (productColeman_of_presentations actions pres) productJZ quotients
  refine uniformity_from_comparisons hg y models.eligible (split.stratifications powers)
    (langFor_schemeHeight external) D ρ faithful rank jz decomp E allLevels lombardo ?_ ?_ ?_
  · intro K _ _ A ha hd
    exact ⟨(geo A ha hd).embedding, ⟨(geo A ha hd).torus⟩⟩
  · intro K _ _ A ha hd p hp
    let z := geo A ha hd
    exact ⟨z.D, z.group, z.top, z.sep, z.action, z.continuous, ⟨z.red, z.red_injective⟩,
      imageGeometry_of_inputs A z p (pairing A ha hd p)⟩
  · intro K _ _ A ha hd p hp
    exact lombardoOnImages_of_descent A p lombardo (geo A ha hd).descent (cm K p)

end Q473.Main
