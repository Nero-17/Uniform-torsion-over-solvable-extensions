import Mathlib

namespace Q473.ModelsRetract

open MulOpposite

variable {R : Type*} [Ring R]

def right (e : R) : Submodule Rᵐᵒᵖ R where
  carrier := {x | e * x = x}
  zero_mem' := mul_zero e
  add_mem' := by
    intro x y hx hy
    exact (mul_add e x y).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' := by
    intro r x hx
    change e * (x * r.unop) = x * r.unop
    rw [← mul_assoc, show e * x = x from hx]

variable {e f : R}

def gen (he : e * e = e) : right e := ⟨e, he⟩

lemma eval_mul (he : e * e = e) (T : right e →ₗ[Rᵐᵒᵖ] right f)
    (x : right e) :
    (T (gen he) : R) * (x : R) = (T x : R) := by
  have h : op (x : R) • gen he = x := by
    apply Subtype.ext
    exact x.property
  have k := T.map_smul (op (x : R)) (gen he)
  rw [h] at k
  exact congrArg Subtype.val k.symm

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module Rᵐᵒᵖ M] [Module Rᵐᵒᵖ N]

def move (E : M ≃ₗ[Rᵐᵒᵖ] right e) (F : N ≃ₗ[Rᵐᵒᵖ] right f)
    (u : M →ₗ[Rᵐᵒᵖ] N) : right e →ₗ[Rᵐᵒᵖ] right f :=
  F.toLinearMap.comp (u.comp E.symm.toLinearMap)

theorem transport (he : e * e = e) (hf : f * f = f)
    (E : M ≃ₗ[Rᵐᵒᵖ] right e) (F : N ≃ₗ[Rᵐᵒᵖ] right f)
    (u : M →ₗ[Rᵐᵒᵖ] N) (v : N →ₗ[Rᵐᵒᵖ] M) (a : ℕ)
    (vu : ∀ x, v (u x) = a • x) (uv : ∀ y, u (v y) = a • y) :
    let U := move E F u
    let V := move F E v
    (∀ x, V (U x) = a • x) ∧ (∀ y, U (V y) = a • y) ∧
    U (gen he) = F (u (E.symm (gen he))) ∧
    V (gen hf) = E (v (F.symm (gen hf))) ∧
    (V (gen hf) : R) * (U (gen he) : R) = a • e ∧
    (U (gen he) : R) * (V (gen hf) : R) = a • f := by
  let U := move E F u
  let V := move F E v
  have hE (x : right e) : V (U x) = a • x := by
    change E (v (F.symm (F (u (E.symm x))))) = _
    rw [F.symm_apply_apply, vu, map_nsmul, E.apply_symm_apply]
  have hF (y : right f) : U (V y) = a • y := by
    change F (u (E.symm (E (v (F.symm y))))) = _
    rw [E.symm_apply_apply, uv, map_nsmul, F.apply_symm_apply]
  refine ⟨hE, hF, rfl, rfl, ?_, ?_⟩
  · exact (eval_mul hf V (U (gen he))).trans (congrArg Subtype.val (hE (gen he)))
  · exact (eval_mul he U (V (gen hf))).trans (congrArg Subtype.val (hF (gen hf)))

end Q473.ModelsRetract
