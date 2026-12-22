import Q473Plus.Effect.ClosedOverOpen
import Q473Plus.Effect.DimensionDrop
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (F : GeometricFamily K)
theorem complement_immersion_fibre_lt {U : Set F.X} (op : IsOpen U)
    {Y : Scheme.{0}} (j : Y ⟶ F.X) [IsClosedImmersion j]
    (hj : Set.range j ⊆ Uᶜ) (b : F.B) (hit : b ∈ F.π '' U)
    [IrreducibleSpace ↥(F.π ⁻¹' {b})] {r : ℕ}
    (dim : topologicalKrullDim ↥(F.π ⁻¹' {b}) ≤ r) :
    topologicalKrullDim ↥((j ≫ F.π) ⁻¹' {b}) < r := by
  exact lt_of_le_of_lt (({F with total := Uᶜ} : GeometricFamily K).closed_fibre_dim j hj b)
    (fibre_dim_lt F.π dim op hit)

theorem reduced_complement_fibre_lt {U : Set F.X} (op : IsOpen U)
    (b : F.B) (hit : b ∈ F.π '' U)
    [IrreducibleSpace ↥(F.π ⁻¹' {b})] {r : ℕ}
    (dim : topologicalKrullDim ↥(F.π ⁻¹' {b}) ≤ r) :
    topologicalKrullDim ↥((((({F with total := Uᶜ} : GeometricFamily K).totalIdeal
      op.isClosed_compl).subschemeι) ≫ F.π) ⁻¹' {b}) < r := by
  exact F.complement_immersion_fibre_lt op _
    (({F with total := Uᶜ} : GeometricFamily K).totalIdeal_range op.isClosed_compl).subset b hit dim
end Q473Plus.Effect.Payload.GeometricFamily
