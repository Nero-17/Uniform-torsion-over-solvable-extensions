import Mathlib
namespace Q473Plus.Lie.Grid.Model

variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

def markingCoordinates90 (b : V ≃ₗ[ZMod 3] W) :
    (V ≃ₗ[ZMod 3] W) ≃ (V ≃ₗ[ZMod 3] V) where
  toFun p := p.trans b.symm
  invFun f := f.trans b
  left_inv p := by ext x; exact b.apply_symm_apply (p x)
  right_inv f := by ext x; exact b.symm_apply_apply (f x)

def markingRight90 (p : V ≃ₗ[ZMod 3] W) (u : V ≃ₗ[ZMod 3] V) :
    V ≃ₗ[ZMod 3] W := u.trans p

theorem marking_right_coordinates90 (b p : V ≃ₗ[ZMod 3] W) (u : V ≃ₗ[ZMod 3] V) :
    markingCoordinates90 b (markingRight90 p u) = markingCoordinates90 b p * u := by
  ext x
  rfl

theorem marking_right_laws90 (p : V ≃ₗ[ZMod 3] W) (u v : V ≃ₗ[ZMod 3] V) :
    markingRight90 p 1 = p ∧ markingRight90 (markingRight90 p u) v = markingRight90 p (u*v) := by
  constructor <;> ext x <;> rfl

#print axioms marking_right_coordinates90
#print axioms marking_right_laws90
end Q473Plus.Lie.Grid.Model
