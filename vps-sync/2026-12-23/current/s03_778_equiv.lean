import Mathlib

namespace Q473Plus.Surface778
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  (B : V →ₗ[R] V →ₗ[R] R) (alt : ∀ x, B x x = 0) (v : V) (a : R)

def transLinear : V →ₗ[R] V where
  toFun x := x + (a * B x v) • v
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply, mul_add, add_smul]
    ac_rfl
  map_smul' c x := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
      smul_add, smul_smul]
    rw [mul_left_comm a c]

include alt in
theorem transCancel (x : V) :
    transLinear B v (-a) (transLinear B v a x) = x := by
  change x + (a * B x v) • v + (-a * B (x + (a * B x v) • v) v) • v = x
  simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, alt, neg_mul,
    add_assoc]

def transEquiv (h : ∀ x, B x x = 0) : V ≃ₗ[R] V where
  toLinearMap := transLinear B v a
  invFun := transLinear B v (-a)
  left_inv := transCancel B h v a
  right_inv := by
    intro x
    change transLinear B v a (transLinear B v (-a) x) = x
    simpa only [neg_neg] using transCancel B h v (-a) x

theorem transEquiv_apply (x : V) :
    transEquiv B v a alt x = x + (a * B x v) • v := rfl

theorem transEquiv_symm_apply (x : V) :
    (transEquiv B v a alt).symm x = x + (-a * B x v) • v := rfl

theorem transEquiv_symm :
    (transEquiv B v a alt).symm = transEquiv B v (-a) alt := by
  ext x
  rfl

end Q473Plus.Surface778
