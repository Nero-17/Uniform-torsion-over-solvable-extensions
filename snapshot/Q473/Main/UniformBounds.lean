import Q473.Main.OrderTheorem
import Q473.Division.WeilIsogeny
import Q473.Division.LombardoGround
import Q473.CountBridge.IntrinsicHilbert

namespace Q473.Main
open AlgebraicGeometry CategoryTheory
open Q473.Variety Q473.Division Q473.PolarBridge Q473.ModelBridge
open Q473.DepthBridge Q473.PrimeBridge Q473.CountBridge Q473.Height

theorem weak_lang_to_uniform_bounds
    {g d : ℕ} (hg : 0 < g)
    (lang : WeakLang)
    (analytic : GeometricUniformisation)
    (level : SymplecticUniformisation) (lattices : OrderLatticeFiniteness) (add : GeneralTypeAddition)
    (piece : ∀ (k : Type) [Field k] [NumberField k], IntegralOpenInput k)
    (power : ∀ (k : Type) [Field k] [NumberField k], AbramovichInput k)
    (spread : ∀ (k : Type) [Field k] [NumberField k], DominantSpreading k)
    (isogenies : IsogenyDecomposition)
    (quotients : FiniteSubgroupQuotients) :
    FieldPrimeClaim g d ∧ ∀ h, FieldCardinalityClaim g d h := by
  obtain ⟨opposite, productJZ, jz⟩ := all_order_lattices
    (analytic_from_geometric_uniformisation analytic).1 level lattices g d
  exact torsion_bounds_from_weak_lang hg lang analytic level opposite add piece power spread
    isogenies jz productJZ quotients

theorem relative_jacobian_to_uniform_bounds
    {g d : ℕ} (hg : 0 < g)
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData))
    (analytic : GeometricUniformisation)
    (level : SymplecticUniformisation) (lattices : OrderLatticeFiniteness) (add : GeneralTypeAddition)
    (piece : ∀ (k : Type) [Field k] [NumberField k], IntegralOpenInput k)
    (power : ∀ (k : Type) [Field k] [NumberField k], AbramovichInput k)
    (spread : ∀ (k : Type) [Field k] [NumberField k], DominantSpreading k)
    (serre : CoordinateHyperplaneHilbert)
    (isogenies : IsogenyDecomposition)
    (quotients : FiniteSubgroupQuotients)
    (simple : ∀ (K : Type) [Field K] [NumberField K], SimpleQuasiInverse (AlgebraicClosure K))
    (weil : PolarisedWeilPairings) (cmBound : LombardoGround) :
    WeakLang ∧ ProductColeman ∧
    (∀ n D : ℕ, 0 < n → ∃ s : Set (FixedDimension n D), s.Finite ∧
      ∀ i : FixedDimension n D, ∃ j ∈ s,
        Nonempty (↥(geometricEndRing i.val.variety) ≃+* ↥(geometricEndRing j.val.variety))) ∧
    FieldPrimeClaim g d ∧ (∀ h, FieldCardinalityClaim g d h) ∧ DivisionClaim g d := by
  obtain ⟨opposite, productJZ, jz⟩ := all_order_lattices
    (analytic_from_geometric_uniformisation analytic).1 level lattices g d
  obtain ⟨lombardo, cm⟩ := lombardoFixed_of_ground cmBound
  exact theorems_from_projective_geometry hg external analytic level opposite add piece power
    spread (projectiveHyperplaneTheorems_of_intrinsic serre) isogenies jz productJZ quotients
    simple (fun K _ _ => weilDualityOver_of_isogeny K weil) lombardo cm

end Q473.Main
