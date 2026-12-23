import Mathlib

namespace Q473.S05.MarkPairB

/-- Write Weil values additively in the fixed level-N coordinates.
T is the induced map on torsion and F is the integral map pT. -/
theorem inverse_mark_symplectic
    (p N : ℕ) (hp : p.Coprime N)
    {X Y XD YD M : Type*}
    [AddCommGroup X] [Module (ZMod N) X]
    [AddCommGroup Y] [Module (ZMod N) Y]
    [AddCommGroup XD] [Module (ZMod N) XD]
    [AddCommGroup YD] [Module (ZMod N) YD]
    (wx : X →ₗ[ZMod N] XD →ₗ[ZMod N] ZMod N)
    (wy : Y →ₗ[ZMod N] YD →ₗ[ZMod N] ZMod N)
    (lx : X →ₗ[ZMod N] XD) (ly : Y →ₗ[ZMod N] YD)
    (T : X ≃ₗ[ZMod N] Y) (F : X →ₗ[ZMod N] Y)
    (dual : YD →ₗ[ZMod N] XD)
    (hF : ∀ x, F x = (p : ZMod N) • T x)
    (hfun : ∀ x z, wy (F x) z = wx x (dual z))
    (hpull : ∀ y, dual (ly (F y)) = ((p : ZMod N)^2) • lx y)
    (mark : M → Y) (std : M → M → ZMod N)
    (hs : ∀ a b, wy (mark a) (ly (mark b)) = std a b) :
    ∀ a b, wx (T.symm (mark a)) (lx (T.symm (mark b))) = std a b := by
  have hT (x y : X) : wy (T x) (ly (T y)) = wx x (lx y) := by
    have h := hfun x (ly (F y))
    rw [hpull, hF, hF] at h
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, pow_two, mul_assoc] at h
    have hu : IsUnit (p : ZMod N) := (ZMod.unitOfCoprime p hp).isUnit
    exact hu.mul_left_cancel (hu.mul_left_cancel h)
  intro a b
  rw [← hT, T.apply_symm_apply, T.apply_symm_apply, hs]

end Q473.S05.MarkPairB

