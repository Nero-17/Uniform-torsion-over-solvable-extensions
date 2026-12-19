import Q473.Main.Geometric
noncomputable section
namespace Q473.Main
open AlgebraicGeometry CategoryTheory
open Q473.Variety Q473.Division Q473.PolarBridge Q473.ModelBridge
open Q473.DepthBridge Q473.PrimeBridge Q473.CountBridge Q473.Height

/-- Geometric input for positive-dimensional products with their quotients.
The height inequality is supplied once, independently of the dimension. -/
def ProductModuli : Prop :=
  ∀ a D n : ℕ, n ≤ a → 0 < n →
    ∃ (k : Type) (_ : Field k) (_ : NumberField k)
      (Y : Scheme.{0}) (y : Y ⟶ ptSpec k)
      (u : ℕ) (good : VarietyProperty.{0}),
      HasControlledWeilModels y (D * levelBound (16 * n) u) good ∧
      GeometricSplitting k ∧ FiberPowerInput k good schemeHeightTarget ∧
      ∀ i : {i : ProductEntry a D // i.variety.dim = n},
        Nonempty (Presentation y (16*n) u i.val.K (productOrder i.val))

theorem product_presentations_of_jacobian
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData))
    (moduli : ProductModuli) : ProductPresentations := by
  intro a D n hn hp
  obtain ⟨k, hk, hnf, Y, y, u, good, models, split, powers, data⟩ :=
    moduli a D n hn hp
  let : Field k := hk
  let : NumberField k := hnf
  exact ⟨k, hk, inferInstance, inferInstance, inferInstance, Y, y, u,
    Controlled (k := k) good, schemeHeightTarget, models.eligible,
    split.stratifications powers, langFor_schemeHeight external, data⟩

theorem uniformity_of_individual_quotients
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
    (pres : ProductModuli)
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
  exact uniformity_of_geometric_data hg y models split powers external D ρ faithful rank jz decomp E actions
    (product_presentations_of_jacobian external pres) productJZ quotients lombardo geo pairing cm

end Q473.Main
