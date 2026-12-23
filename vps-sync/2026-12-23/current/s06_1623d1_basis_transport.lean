import Mathlib
import s06_1623d1_homcoords

namespace Q473.HomCoords1623D
noncomputable section
variable {R M N I J K : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J]
  (A : Rᵐᵒᵖ →+* Module.End ℤ M) (B : Rᵐᵒᵖ →+* Module.End ℤ N)
  (b : Module.Basis I ℤ M) (c : Module.Basis J ℤ N) (g : K → Rᵐᵒᵖ)

def rightHom : Submodule ℤ (M →ₗ[ℤ] N) where
  carrier := {f | Compatible A B f}
  zero_mem' := by
    intro r
    ext x
    simp
  add_mem' := by
    intro f h hf hh r
    rw [LinearMap.add_comp, LinearMap.comp_add, hf r, hh r]
  smul_mem' := by
    intro n f hf r
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hf r]

def matrixSpace : Submodule ℤ (Matrix J I ℤ) where
  carrier := {T | Intertwines A B b c g T}
  zero_mem' := by
    intro k
    simp
  add_mem' := by
    intro T U hT hU k
    rw [Matrix.add_mul, Matrix.mul_add, hT k, hU k]
  smul_mem' := by
    intro n T hT k
    rw [Matrix.smul_mul, Matrix.mul_smul, hT k]

variable (hg : AddSubgroup.closure (Set.range g) = ⊤)

def coordinateEquiv (gen : AddSubgroup.closure (Set.range g) = ⊤) :
    rightHom A B ≃ₗ[ℤ] matrixSpace A B b c g where
  toFun f := coords A B b c g gen f
  invFun T := (coords A B b c g gen).symm T
  left_inv f := (coords A B b c g gen).symm_apply_apply f
  right_inv T := (coords A B b c g gen).apply_symm_apply T
  map_add' f h := Subtype.ext (map_add (LinearMap.toMatrix b c) f.val h.val)
  map_smul' n f := Subtype.ext (map_smul (LinearMap.toMatrix b c) n f.val)

include hg in
theorem pairedBases :
    ∃ (n : ℕ) (D : Module.Basis (Fin n) ℤ (matrixSpace A B b c g))
      (H : Module.Basis (Fin n) ℤ (rightHom A B)),
      H = D.map (coordinateEquiv A B b c g hg).symm ∧
      ∀ t, LinearMap.toMatrix b c (H t).val = (D t).val := by
  obtain ⟨n, D⟩ := Submodule.basisOfPid (Matrix.stdBasis ℤ J I) (matrixSpace A B b c g)
  let e := coordinateEquiv A B b c g hg
  refine ⟨n, D, D.map e.symm, rfl, ?_⟩
  intro t
  rw [Module.Basis.map_apply]
  exact congrArg (fun T : matrixSpace A B b c g => T.val) (e.apply_symm_apply (D t))

end
end Q473.HomCoords1623D
