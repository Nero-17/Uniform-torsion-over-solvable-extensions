import Q473.Main.Coleman
noncomputable section
namespace Q473.Main
open AlgebraicGeometry CategoryTheory
open Q473.Variety Q473.Division Q473.PolarBridge Q473.ModelBridge
open Q473.DepthBridge Q473.PrimeBridge Q473.CountBridge Q473.Height

theorem uniformity_of_fixed_moduli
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
    (lombardo : ℕ → ℕ → ℕ)
    (geo : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K),
      A.dim = g → Module.finrank ℚ K ≤ d → GeometricInputs A)
    (pairing : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K),
      ∀ (ha : A.dim = g) (hd : Module.finrank ℚ K ≤ d) (p : ℕ) [Fact p.Prime],
      ImagePairings A (geo A ha hd) p)
    (cm : ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
      LombardoFixed K p lombardo) :
    FieldPrimeClaim g d ∧ (∀ h, FieldCardinalityClaim g d h) ∧ DivisionClaim g d := by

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
  refine uniformity_from_comparisons hg y models.eligible (split.stratifications powers)
    lang D ρ faithful rank jz decomp E allLevels lombardo ?_ ?_ ?_
  · intro K _ _ A ha hd
    exact ⟨(geo A ha hd).embedding, ⟨(geo A ha hd).torus⟩⟩
  · intro K _ _ A ha hd p hp
    let z := geo A ha hd
    exact ⟨z.D, z.group, z.top, z.sep, z.action, z.continuous, ⟨z.red, z.red_injective⟩,
      imageGeometry_of_inputs A z p (pairing A ha hd p)⟩
  · intro K _ _ A ha hd p hp
    exact lombardoOnImages_of_descent A p lombardo (geo A ha hd).descent (cm K p)

end Q473.Main
