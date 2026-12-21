import Q473StrataGenericHitNative30
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory

def closedComplementFiberNative42 {B X : Scheme.{0}}
    (p : X ⟶ B) (U : Set X) (b : B) :
    ↥(Subtype.val ⁻¹' Uᶜ : Set ↥(p ⁻¹' {b})) ≃ₜ
      ↥((fun x : ↥(Uᶜ : Set X) => p x.val) ⁻¹' {b}) where
  toFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  invFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem closedComplementDimNative42 {B X : Scheme.{0}}
    (p : X ⟶ B) (U : Set X) (b : B) :
    topologicalKrullDim ↥(Subtype.val ⁻¹' Uᶜ : Set ↥(p ⁻¹' {b})) =
      topologicalKrullDim ↥((fun x : ↥(Uᶜ : Set X) => p x.val) ⁻¹' {b}) := by
  let e := closedComplementFiberNative42 p U b
  exact le_antisymm e.isInducing.topologicalKrullDim_le e.symm.isInducing.topologicalKrullDim_le

#print axioms closedComplementDimNative42
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
