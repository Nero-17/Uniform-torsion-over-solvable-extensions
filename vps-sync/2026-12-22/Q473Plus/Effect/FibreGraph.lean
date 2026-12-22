import Q473Plus.Effect.BranchLabels
import Q473Plus.Effect.OpenImage
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {K : Type} [Field K] {T : Scheme.{0}} (F : GeometricFamily K)

theorem overBranches_closed_graph (q : F.X ⟶ T) (r : T ⟶ F.B) [IsSeparated r]
    (factor : q ≫ r = F.π) :
    IsClosedImmersion (pullback.lift (𝟙 F.X) q
      ((Category.id_comp F.π).trans factor.symm) : F.X ⟶ pullback F.π r) := by
  have : IsClosedImmersion (pullback.lift (𝟙 F.X) q
      ((Category.id_comp F.π).trans factor.symm) ≫ pullback.fst F.π r) := by
    rw [pullback.lift_fst]
    infer_instance
  exact IsClosedImmersion.of_comp _ (pullback.fst F.π r)

theorem openImage_graph (U : F.X.Opens) (V : F.B.Opens) (e : U ≤ F.π ⁻¹ᵁ V) :
    IsImmersion (pullback.lift U.ι (F.π.resLE V U e)
      (Scheme.Hom.resLE_comp_ι F.π e).symm : U.toScheme ⟶ pullback F.π V.ι) := by
  have : IsImmersion (pullback.lift U.ι (F.π.resLE V U e)
      (Scheme.Hom.resLE_comp_ι F.π e).symm ≫ pullback.fst F.π V.ι) := by
    rw [pullback.lift_fst]
    infer_instance
  exact IsImmersion.of_comp _ (pullback.fst F.π V.ι)
#print axioms overBranches_closed_graph
#print axioms openImage_graph
end Q473Plus.Effect.Payload.GeometricFamily
