import Q473StrataClosedSourceDimNative46
import Q473StrataActualReductionNative13
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry Topology Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false

theorem actualComplementNative50 {X B : Scheme.{0}} (p : X ⟶ B) (U : Set X) (op : IsOpen U) :
    ∃ (Y : Scheme.{0}) (j : Y ⟶ X), IsClosedImmersion j ∧ AlgebraicGeometry.IsReduced Y ∧
      Set.range j = Uᶜ ∧ ∀ b : B, topologicalKrullDim ↥((j ≫ p) ⁻¹' {b}) =
      topologicalKrullDim ↥(Subtype.val ⁻¹' Uᶜ : Set ↥(p ⁻¹' {b})) := by
  let Z : TopologicalSpace.Closeds X := ⟨Uᶜ,op.isClosed_compl⟩
  let j := (vanishingIdeal Z).subschemeι
  have hr : Set.range j = Uᶜ := by
    unfold j
    rw [range_subschemeι,coe_support_vanishingIdeal]
    rfl
  let e := j.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  refine ⟨_,j,inferInstance,vanishingSubscheme_reduced Z,hr,?_⟩
  intro b
  exact closedSourceDimNative46 p U e j (fun _ => rfl) b

#print axioms actualComplementNative50
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

