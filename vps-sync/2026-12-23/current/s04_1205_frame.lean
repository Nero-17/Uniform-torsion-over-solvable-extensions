import Mathlib

namespace Frame1205

variable {A K : Type*} [AddCommGroup A] [Field K]

def lift (x : A) (u : A → Kˣ) : Equiv.Perm (A × K) where
  toFun q := (q.1 + x, u q.1 • q.2)
  invFun q := (q.1 - x, (u (q.1 - x))⁻¹ • q.2)
  left_inv := by rintro ⟨a,t⟩; simp
  right_inv := by rintro ⟨a,t⟩; simp

def changeFrame (w : A → Kˣ) (x : A) (u : A → Kˣ) (a : A) :=
  w (a+x) * u a / w a

def ratio (x y : A) (u v : A → Kˣ) (z : A) :=
  u (z-x) * v (z-x-y) / (v (z-y) * u (z-x-y))

variable (x y : A) (u v w : A → Kˣ) (z : A) (t : K)

theorem orders :
    lift x u (lift y v (z,t)) = (z+y+x, (u (z+y) * v z) • t) ∧
    lift y v (lift x u (z,t)) = (z+x+y, (v (z+x) * u z) • t) := by
  simp [lift, mul_smul]

theorem commutator :
    lift x u (lift y v ((lift x u).symm ((lift y v).symm (z,t)))) =
      (z, ratio x y u v z • t) := by
  have e : z-y-x = z-x-y := by abel
  simp only [lift, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, e, sub_add_cancel,
    ← mul_smul, ratio, div_eq_mul_inv, mul_inv_rev, mul_assoc]

theorem frame_action :
    lift x (changeFrame w x u) (z, w z • t) = (z+x, w (z+x) • (u z • t)) := by
  simp [lift, changeFrame, ← mul_smul]

theorem frame_invariant :
    ratio x y (changeFrame w x u) (changeFrame w y v) z = ratio x y u v z := by
  have e : z-x-y+x = z-y := by abel
  unfold ratio changeFrame
  rw [sub_add_cancel, sub_add_cancel, e, sub_add_cancel]
  apply Units.ext
  simp only [Units.val_mul, div_eq_mul_inv, Units.val_inv_eq_inv_val]
  field_simp
  <;> ring

end Frame1205
