import Q473.PolarBridge.Geometry

/-! Twisting a biadditive Weil pairing by an integral block matrix. -/

namespace Q473.PolarBridge

open Q473.Polar
open scoped Matrix.Module

/-- The adjoint relation on the level group suffices for the pullback
formula for every integral matrix. -/
structure WeilForm (S G V : Type) [Ring S] [StarRing S] [AddCommGroup G] [AddCommGroup V]
    [Module (Matrix (Fin 2) (Fin 2) S) G] where
  e : (G × G) →+ (G × G) →+ V
  adjoint : ∀ (B : FourMatrix S) (x y : G × G),
    e (levelOperator B x) y = e x (levelOperator (star B) y)

namespace WeilForm

variable {S G V : Type} [Ring S] [StarRing S] [AddCommGroup G] [AddCommGroup V]
    [Module (Matrix (Fin 2) (Fin 2) S) G]

theorem operator_one (x : G × G) : levelOperator (1 : FourMatrix S) x = x := by
  unfold levelOperator
  rw [one_smul]
  rfl

theorem operator_mul (B C : FourMatrix S) (x : G × G) :
    levelOperator (B * C) x = levelOperator B (levelOperator C x) := by
  have h (v : Fin 2 → G) : blockColumn (v 0, v 1) = v := by
    funext i
    fin_cases i <;> rfl
  unfold levelOperator
  rw [mul_smul, h]

theorem operator_zsmul (a : ℤ) (H : FourMatrix S) (x : G × G) :
    levelOperator (a • H) x = a • levelOperator H x := by
  let act : FourMatrix S →+ (G × G) :=
    { toFun := fun B => levelOperator B x
      map_zero' := by
        unfold levelOperator
        rw [zero_smul]
        rfl
      map_add' := by
        intro B C
        unfold levelOperator
        rw [add_smul]
        rfl }
  change act (a • H) = a • act H
  rw [map_zsmul]

variable (W : WeilForm S G V)

def pair (H : FourMatrix S) (x y : G × G) : V := W.e x (levelOperator H y)

theorem scale (a : ℤ) (H : FourMatrix S) (x y : G × G) :
    W.pair (a • H) x y = a • W.pair H x y := by
  unfold pair
  rw [operator_zsmul, map_zsmul]

theorem bil (a : ℕ) (x y : G × G) :
    W.pair 1 (a • x) (a • y) = a ^ 2 • W.pair 1 x y := by
  unfold pair
  rw [operator_one, operator_one, map_nsmul W.e, AddMonoidHom.smul_apply,
    map_nsmul, smul_smul, pow_two]

theorem pull (B : FourMatrix S) (x y : G × G) :
    W.pair (star B * B) x y = W.pair 1 (levelOperator B x) (levelOperator B y) := by
  unfold pair
  rw [operator_one, W.adjoint, operator_mul]

end WeilForm

end Q473.PolarBridge
