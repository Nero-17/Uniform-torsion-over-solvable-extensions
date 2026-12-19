import Q473.Main.GroundColeman
import Q473.Division.PoincareComplete
import Q473.Division.FiniteQuotientComplete
import Q473.Division.LombardoIsogeny

namespace Q473.Main
open Q473.Variety Q473.Division Q473.PolarBridge Q473.ModelBridge
open Q473.DepthBridge Q473.PrimeBridge Q473.CountBridge Q473.Height

/-- The ground-field form of Coleman alone supplies both catalogues.
No fine moduli space or general-type statement is used in this implication. -/
theorem uniform_bounds_of_ground_coleman {g d : ℕ} (hg : 0 < g)
    (ground : NaturalColeman) (analytic : GeometricUniformisation)
    (polar : PolarisedComparisons) (lattices : OrderLatticeFiniteness)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients) :
    FieldPrimeClaim g d ∧ ∀ h, FieldCardinalityClaim g d h := by
  have uniform := analytic_from_geometric_uniformisation analytic
  have c : IntegralComparison := uniform.1.integral
  have geom := geometric_of_ground_coleman c.actions ground
  obtain ⟨_, productJZ, jz⟩ := all_order_lattices_of_comparison uniform.1 polar lattices g d
  exact torsion_bounds_of_coleman (naturalColeman_iff_product.mp ground)
    (geometric_of_naturalGeometricColeman geom g d hg) uniform
    (isogenyDecomposition_of_geometric analytic
      (fun K _ _ => simpleQuasiInverse (AlgebraicClosure K))
      (geometricIsogenyDecomposition poincare)) jz productJZ
    (finite_quotients_of_comparison (quotients_of_finite_etale quotients) (fun A => c.complex A))

theorem arithmetic_uniformity
    {g d : ℕ} (hg : 0 < g)
    (external : FixedRelativeJacobian) (serre : SerreHyperplaneHilbert)
    (analytic : GeometricUniformisation)
    (level : SymplecticUniformisation) (lattices : OrderLatticeFiniteness) (add : GeneralTypeAddition)
    (piece : ∀ (k : Type) [Field k] [NumberField k], SmoothAffineFactorisation k)
    (power : ∀ (k : Type) [Field k] [NumberField k], AbramovichInput k)
    (spread : ∀ (k : Type) [Field k] [NumberField k], DominantSpreading k)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (weil : PolarisedWeilPairings) (cmBound : LombardoCM) :
    WeakLang ∧ NaturalColeman ∧ NaturalGeometricColeman ∧
    FieldPrimeClaim g d ∧ (∀ h, FieldCardinalityClaim g d h) ∧ DivisionClaim g d := by
  obtain ⟨lang, catalog, geom, result⟩ := geometric_uniformity (d := d) hg external serre
    analytic level lattices add piece power spread (geometricIsogenyDecomposition poincare)
    (quotients_of_finite_etale quotients) weil (lombardoGround_of_CM analytic cmBound)
  exact ⟨lang, naturalColeman_of_product catalog, naturalGeometricColeman_of_geometric geom, result⟩

end Q473.Main
