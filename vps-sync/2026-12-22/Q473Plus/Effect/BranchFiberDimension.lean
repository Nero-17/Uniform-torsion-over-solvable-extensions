import Q473Plus.Effect.BranchLabels
import Q473Plus.Effect.OpenImage
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] {T : Scheme.{0}} (F : GeometricFamily K) {n : ℕ}

private theorem fibre_dim_of_square {X Y : Scheme.{0}} (f : X ⟶ Y) (i : X ⟶ F.X) (j : Y ⟶ F.B)
    (ind : Topology.IsInducing i) (eq : f ≫ j = i ≫ F.π)
    (bd : ∀ b, topologicalKrullDim ↥(F.π ⁻¹' {b}) < n) (y : Y) :
    topologicalKrullDim ↥(f ⁻¹' {y}) < n := by
  have inside (x : ↥(f ⁻¹' {y})) : i x.val ∈ F.π ⁻¹' {j y} := by
    change F.π (i x.val) = j y
    rw [← Scheme.Hom.comp_apply, ← eq, Scheme.Hom.comp_apply, show f x.val = y from x.property]
  exact lt_of_le_of_lt ((ind.comp Topology.IsInducing.subtypeVal).codRestrict inside).topologicalKrullDim_le
    (bd (j y))

theorem overBranches_fibre_dim (q : F.X ⟶ T) (r : T ⟶ F.B) (factor : q ≫ r = F.π)
    (bd : ∀ b, topologicalKrullDim ↥(F.π ⁻¹' {b}) < n) :
    ∀ b, topologicalKrullDim ↥((F.overBranches q r).π ⁻¹' {b}) < n :=
  F.fibre_dim_of_square q (𝟙 _) r Topology.IsInducing.id
    (by rw [Category.id_comp,factor]) bd

theorem openImage_fibre_dim (U : F.X.Opens) (V : F.B.Opens) (e : U ≤ F.π ⁻¹ᵁ V)
    (bd : ∀ b, topologicalKrullDim ↥(F.π ⁻¹' {b}) < n) :
    ∀ b, topologicalKrullDim ↥((F.openImage U V e).π ⁻¹' {b}) < n :=
  F.fibre_dim_of_square (F.π.resLE V U e) U.ι V.ι U.ι.isOpenEmbedding.isInducing
    (Scheme.Hom.resLE_comp_ι F.π e) bd

#print axioms overBranches_fibre_dim
#print axioms openImage_fibre_dim
end Q473Plus.Effect.Payload.GeometricFamily
