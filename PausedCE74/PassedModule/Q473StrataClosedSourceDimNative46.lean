import Q473StrataClosedComplementTableNative44
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory TopologicalSpace

def sourceFiberNative46 {X Y B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (C : Set X) (e : Y ≃ₜ ↥C) (p : X → B) (b : B) :
    ↥((p ∘ Subtype.val ∘ e) ⁻¹' {b}) ≃ₜ
      ↥((p ∘ (Subtype.val : ↥C → X)) ⁻¹' {b}) where
  toFun y := ⟨e y.val,y.property⟩
  invFun x := ⟨e.symm x.val,by
    change p (e (e.symm x.val)).val = b
    rw [e.apply_symm_apply]
    exact x.property⟩
  left_inv y := Subtype.ext (e.symm_apply_apply y.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem closedSourceDimNative46 {X B Y : Scheme.{0}} (p : X ⟶ B)
    (U : Set X) (e : ↥Y ≃ₜ ↥(Uᶜ : Set X)) (j : Y ⟶ X)
    (comm : ∀ y : Y, j y = (e y).val) (b : B) :
    topologicalKrullDim ↥((j ≫ p) ⁻¹' {b}) =
      topologicalKrullDim ↥(Subtype.val ⁻¹' Uᶜ : Set ↥(p ⁻¹' {b})) := by
  rw [closedComplementDimNative42]
  have eq : ((j ≫ p) ⁻¹' {b} : Set Y) = ((fun x : X => p x) ∘ Subtype.val ∘ e) ⁻¹' {b} := by
    ext y
    change p (j y) = b ↔ p (e y).val = b
    rw [comm]
  rw [eq]
  let h := sourceFiberNative46 Uᶜ e (fun x : X => p x) b
  exact le_antisymm h.isInducing.topologicalKrullDim_le h.symm.isInducing.topologicalKrullDim_le

#print axioms closedSourceDimNative46
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
