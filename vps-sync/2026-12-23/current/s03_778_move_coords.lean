import s03_782_move
import s03_778_reduce
import s03_778_equiv

noncomputable section
namespace Q473Plus.Surface778.MoveCoords
open Q473.CE74.Move782

def E (K : Type*) [Field K] : V K ≃ₗ[K] (Fin 4 → K) where
  toFun x := ![x.1, x.2.1, x.2.2.1, x.2.2.2]
  invFun y := (y 0, y 1, y 2, y 3)
  left_inv := by intro x; rfl
  right_inv := by intro y; funext i; fin_cases i <;> rfl
  map_add' := by intro x y; funext i; fin_cases i <;> rfl
  map_smul' := by intro c x; funext i; fin_cases i <;> rfl

variable {K : Type*} [Field K]

theorem pairing (v x : V K) :
    B v x = Reduction.form K (E K v) (E K x) := by
  change B v x = v.1 * x.2.2.1 + v.2.1 * x.2.2.2 -
    (v.2.2.1 * x.1 + v.2.2.2 * x.2.1)
  unfold B
  ring

theorem conjugate (v x : V K) (a : K) :
    E K (transvection v a x) =
      transEquiv (Reduction.form K) (E K v) (-a) Reduction.alt (E K x) := by
  rw [transEquiv_apply, ← pairing]
  change E K (x + (a * B v x) • v) = _
  have h : -a * B x v = a * B v x := by unfold B; ring
  rw [map_add, map_smul, h]

#print axioms pairing
#print axioms conjugate
end Q473Plus.Surface778.MoveCoords
