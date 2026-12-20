import Q473Plus.ActualCoordinates
open AlgebraicGeometry CategoryTheory Q473.Variety
namespace Q473Plus
variable {K : Type} [Field K]
noncomputable def pointSection (A : AbelianVariety K) :
    A.Points ≃ {z : Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ A.obj.left //
      z ≫ A.obj.hom = Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))} where
  toFun z := ⟨z.left, Over.w z⟩
  invFun z := Over.homMk (U := geometricSpec K) (V := A.obj) z.val z.property
  left_inv _ := Over.OverMorphism.ext rfl
  right_inv _ := Subtype.ext rfl

theorem pointSection_val (A : AbelianVariety K) (z : A.Points) :
    (pointSection A z).val = z.left := rfl
end Q473Plus

