import Q473.CountBridge.Uniform
import Q473.CountBridge.HeightLink
import Q473.HeightBridge.GeneratedHeight

open AlgebraicGeometry CategoryTheory Q473.Height

namespace Q473.CountBridge

/-- Uniformity for represented Weil families whose strata admit specialized
maps to targets with canonical height data. -/
theorem bounded_degree_of_height_geometry
    {k : Type} [Field k] [NumberField k] {Y : Scheme.{0}}
    (y : Y ⟶ ptSpec k) (D : ℕ)
    {admissible : Problem k → Prop}
    (models : HasEligibleWeilModels y D admissible)
    (geometry : HasStratifications admissible heightTarget)
    (generated : ∀ (K : Type) [Field K] [NumberField K] (x : Option Unit → K),
      (Set.range x).Finite →
      FieldPlaces.generatedHeight x = _root_.Height.logHeight x / Module.finrank ℚ K)
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData)) :
    ∃ C : ℕ, ∀ (L : Type) [Field L] [Algebra k L] [FiniteDimensional k L],
      Module.finrank k L ≤ D → PointBound (FieldPoints y L) C :=
  bounded_degree_of_geometry y D models geometry (langFor_heightTarget generated external)

theorem langFor_of_relativeJacobian
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData)) :
    LangFor heightTarget :=
  langFor_heightTarget Q473.Height.generated external

/-- The generated-field height comparison follows from invariance of
the normalized projective height under extension of number fields. -/
theorem bounded_degree_of_relativeJacobian
    {k : Type} [Field k] [NumberField k] {Y : Scheme.{0}}
    (y : Y ⟶ ptSpec k) (D : ℕ)
    {admissible : Problem k → Prop}
    (models : HasEligibleWeilModels y D admissible)
    (geometry : HasStratifications admissible heightTarget)
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData)) :
    ∃ C : ℕ, ∀ (L : Type) [Field L] [Algebra k L] [FiniteDimensional k L],
      Module.finrank k L ≤ D → PointBound (FieldPoints y L) C :=
  bounded_degree_of_geometry y D models geometry (langFor_of_relativeJacobian external)

end Q473.CountBridge
