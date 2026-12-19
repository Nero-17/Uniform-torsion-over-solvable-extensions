import Q473.CountBridge.PieceModel
import Q473.CountBridge.SchemeHeight
import Q473.CountBridge.ControlledWeil
import Q473.CountBridge.PolarLink

/-! # Section 3, uniform point count over bounded-degree extensions

The variant for number fields uses the projective-scheme formulation of
the height argument. Geometric splitting and existence of fibre-power maps
are stated independently of any point counting bounds. -/

open AlgebraicGeometry CategoryTheory Q473.Height

namespace Q473.CountBridge

variable {k : Type} [Field k] [NumberField k] {Y : Scheme.{0}} {good : VarietyProperty.{0}}

theorem count_of_fiber_power (y : Y ⟶ ptSpec k) (D : ℕ)
    (models : HasControlledWeilModels y D good)
    (split : GeometricSplitting k)
    (powers : FiberPowerInput k good schemeHeightTarget)
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData)) :
    ∃ C : ℕ, ∀ (L : Type) [Field L] [Algebra k L] [FiniteDimensional k L],
      Module.finrank k L ≤ D → PointBound (FieldPoints y L) C :=
  bounded_degree_of_schemeHeight y D models.eligible (split.stratifications powers) external

theorem polarPoints_of_fiber_power {ι : Type*} (y : Y ⟶ ptSpec k)
    (L : ι → Type) [∀ i, Field (L i)] [∀ i, Algebra ℚ (L i)]
    [∀ i, Algebra k (L i)] [∀ i, IsScalarTower ℚ k (L i)]
    [∀ i, FiniteDimensional ℚ (L i)] (d m : ℕ)
    (models : HasControlledWeilModels y (d * m) good)
    (split : GeometricSplitting k)
    (powers : FiberPowerInput k good schemeHeightTarget)
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData)) :
    ∃ C : ℕ, ∀ i, Module.finrank ℚ (L i) ≤ d * m →
      PointBound (FieldPoints y (L i)) C :=
  polarPoints_of_geometry y L d m models.eligible (split.stratifications powers)
    (langFor_schemeHeight external)

end Q473.CountBridge
