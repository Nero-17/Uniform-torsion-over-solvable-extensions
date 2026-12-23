import Mathlib

namespace Q473.Transpow568

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) (alt : ∀ x, B x x = 0)

def trans (alt : ∀ x, B x x = 0) (v : V) : V ≃ₗ[K] V where
  toFun x := x + B x v • v
  invFun x := x - B x v • v
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply, add_smul]
    abel
  map_smul' c x := by
    simp [map_smul, smul_add, smul_smul]
  left_inv x := by
    simp [map_add, map_smul, alt]
  right_inv x := by
    simp [map_sub, map_smul, alt]

theorem symplectic (v x y : V) :
    B (trans B alt v x) (trans B alt v y) = B x y := by
  have skew : B v y = -B y v := by
    have h := alt (v + y)
    simp only [map_add, LinearMap.add_apply, alt, zero_add, add_zero] at h
    linear_combination h
  change B (x + B x v • v) (y + B y v • v) = B x y
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, alt, skew]
  ring

theorem pow_apply (v x : V) (m : ℕ) :
    (trans B alt v ^ m) x = x + (m : K) • (B x v • v) := by
  induction m with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_smul, add_zero]
    rfl
  | succ m ih =>
    rw [pow_succ']
    change (trans B alt v ^ m) x + B ((trans B alt v ^ m) x) v • v = _
    rw [ih, Nat.cast_succ, add_smul, one_smul]
    simp [map_add, map_smul, alt, add_assoc]

end Q473.Transpow568
