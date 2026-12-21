import Mathlib
open AlgebraicGeometry CategoryTheory
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem pullRestriction178 {X Y : Scheme.{0}} (g : Y ⟶ X) (U : X.Opens)
    (V : Y.Opens) (h : V ≤ g ⁻¹ᵁ U) (s : Γ(X,U)) :
    Y.basicOpen ((g.appLE U V h).hom s) = (g ⁻¹ᵁ X.basicOpen s) ⊓ V := by
  rw [Scheme.preimage_basicOpen]
  unfold Scheme.Hom.appLE
  change Y.basicOpen ((g.app U ≫ Y.presheaf.map (homOfLE h).op) s) = _
  rw [ConcreteCategory.comp_apply, Scheme.basicOpen_res] <;> first | rfl | exact inf_comm _ _

theorem pullUnit178 {X Y : Scheme.{0}} (g : Y ⟶ X) (U : X.Opens)
    (V : Y.Opens) (h : V ≤ g ⁻¹ᵁ U) (a b : Γ(X,U)) (u : Γ(X,U)ˣ)
    (e : a = (u : Γ(X,U)) * b) :
    (g.appLE U V h).hom a =
      (Units.map (g.appLE U V h).hom.toMonoidHom u : Γ(Y,V)) * (g.appLE U V h).hom b := by
  rw [e, map_mul]
  rfl
end Cartier473
