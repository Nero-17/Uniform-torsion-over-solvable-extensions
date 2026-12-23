import Mathlib

namespace Q473.S05.DivideKerRegular

open LinearMap

variable {M : Type*} [AddCommGroup M]

theorem ker_regular (B : LinearMap.BilinForm ℤ M) (hB : B.SeparatingLeft)
    (p : M →ₗ[ℤ] M) (hp : ∀ y, p (p y) = p y)
    (hadj : ∀ x y, B (p x) y = B x (p y)) :
    (LinearMap.BilinForm.restrict B (LinearMap.ker p)).SeparatingLeft := by
  intro x hx
  apply Subtype.ext
  change (x : M) = 0
  apply hB
  intro y
  have hy : y - p y ∈ LinearMap.ker p := by
    rw [LinearMap.mem_ker, map_sub, hp, sub_self]
  have h : B (x : M) (y - p y) = 0 := hx ⟨_, hy⟩
  have hz : p (x : M) = 0 := x.property
  rw [map_sub, ← hadj, hz, map_zero, LinearMap.zero_apply, sub_zero] at h
  exact h

theorem ker_gram_det_ne_zero (B : LinearMap.BilinForm ℤ M) (hB : B.SeparatingLeft)
    (p : M →ₗ[ℤ] M) (hp : ∀ y, p (p y) = p y)
    (hadj : ∀ x y, B (p x) y = B x (p y))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ (LinearMap.ker p)) :
    (LinearMap.BilinForm.toMatrix b (LinearMap.BilinForm.restrict B (LinearMap.ker p))).det ≠ 0 := by
  rw [← Matrix.separatingLeft_iff_det_ne_zero, LinearMap.BilinForm.separatingLeft_toMatrix_iff]
  exact ker_regular B hB p hp hadj

end Q473.S05.DivideKerRegular
