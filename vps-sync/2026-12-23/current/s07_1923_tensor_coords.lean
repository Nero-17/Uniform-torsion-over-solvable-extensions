import Mathlib

open scoped TensorProduct

namespace Q473.Tensor1923

variable {k L V : Type*} [Field k] [Field L] [Algebra k L]
    [AddCommGroup V] [Module k V] {r : ℕ}

noncomputable def coords (β : Module.Basis (Fin r) k L) :
    V ⊗[k] L ≃ₗ[k] (Fin r → V) :=
  (TensorProduct.congr (LinearEquiv.refl k V) β.equivFun).trans
    (TensorProduct.piScalarRight k k V (Fin r))

theorem coords_tmul (β : Module.Basis (Fin r) k L) (x : V) (a : L) (i : Fin r) :
    coords β (x ⊗ₜ[k] a) i = β.equivFun a i • x := by
  simp [coords]

theorem coords_symm (β : Module.Basis (Fin r) k L) (x : Fin r → V) :
    (coords β).symm x = ∑ i, x i ⊗ₜ[k] β i := by
  apply (coords β).injective
  rw [LinearEquiv.apply_symm_apply, map_sum]
  funext j
  simp [Finset.sum_apply, coords_tmul, Module.Basis.equivFun_self, ite_smul]

theorem coords_map (β : Module.Basis (Fin r) k L) (f : V →ₗ[k] V)
    (z : V ⊗[k] L) (i : Fin r) :
    coords β (TensorProduct.map f (LinearMap.id : L →ₗ[k] L) z) i =
      f (coords β z i) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x a => simp [coords_tmul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

end Q473.Tensor1923
