import Mathlib

namespace Audit.G82

variable {R M N G : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem equivariant_of_scaled
    (p : R) (hp : Function.Injective (fun y : N => p • y))
    (source : G → M →ₗ[R] M) (target : G → N →ₗ[R] N)
    (T : M ≃ₗ[R] N)
    (h : ∀ g x, p • T (source g x) = target g (p • T x)) :
    (∀ g x, T (source g x) = target g (T x)) ∧
    (∀ g y, T.symm (target g y) = source g (T.symm y)) := by
  have forward : ∀ g x, T (source g x) = target g (T x) := by
    intro g x
    apply hp
    exact (h g x).trans ((target g).map_smul p (T x))
  refine ⟨forward, ?_⟩
  intro g y
  apply T.injective
  rw [T.apply_symm_apply, forward, T.apply_symm_apply]

theorem equivariant_of_scaled_free
    [IsDomain R] [Module.Free R N] (p : R) (hp : p ≠ 0)
    (source : G → M →ₗ[R] M) (target : G → N →ₗ[R] N)
    (T : M ≃ₗ[R] N)
    (h : ∀ g x, p • T (source g x) = target g (p • T x)) :
    (∀ g x, T (source g x) = target g (T x)) ∧
    (∀ g y, T.symm (target g y) = source g (T.symm y)) := by
  apply equivariant_of_scaled p _ source target T h
  intro x y hxy
  have hz : p • (x - y) = 0 := by
    rw [smul_sub, sub_eq_zero]
    exact hxy
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hp)

end Audit.G82
