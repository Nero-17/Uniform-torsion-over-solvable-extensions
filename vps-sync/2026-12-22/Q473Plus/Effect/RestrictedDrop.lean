import Q473Plus.Effect.ClosedOverOpen
import Q473Plus.Effect.DimensionDrop
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
theorem restricted_complement_fibres_lt {K : Type} [Field K] (F : GeometricFamily K)
    {V : Set F.B} {U : Set F.X} (ov : IsOpen V) (ou : IsOpen U)
    (hit : V ⊆ F.π '' U) {r : ℕ}
    (irr : ∀ b ∈ V, IrreducibleSpace ↥(F.π ⁻¹' {b}))
    (dim : ∀ b ∈ V, topologicalKrullDim ↥(F.π ⁻¹' {b}) ≤ r)
    (b : (({F with base := V, total := Uᶜ} : GeometricFamily K).closedOverOpen ov ou.isClosed_compl).B) :
    topologicalKrullDim ↥((({F with base := V, total := Uᶜ} : GeometricFamily K).closedOverOpen ov ou.isClosed_compl).π ⁻¹' {b}) < r := by
  let G : GeometricFamily K := {F with base := V, total := Uᶜ}
  let W := G.openBase ov
  let i := (G.totalIdeal ou.isClosed_compl).subschemeι
  have hb : W.ι b ∈ V := b.property
  haveI := irr _ hb
  exact lt_of_le_of_lt ((open_fiber_dim W (i ≫ G.π) b).trans
    (G.closed_fibre_dim i (G.totalIdeal_range ou.isClosed_compl).le (W.ι b)))
    (fibre_dim_lt F.π (dim _ hb) ou (hit hb))
end Q473Plus.Effect.Payload.GeometricFamily
