import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Tower

namespace Q473.CommonKernel

variable {L E : Type*} [Field L] [Field E] [Algebra L E]

theorem kernel_finrank_baseChange (E : Type*) [Field E] [Algebra L E]
    {V W : Type*} [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]
    (f : V →ₗ[L] W) :
    Module.finrank E (LinearMap.ker (f.baseChange E)) =
      Module.finrank L (LinearMap.ker f) := by
  let i := (LinearMap.ker f).subtype
  have he : Function.Exact (i.baseChange E) (f.baseChange E) := by
    rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_exact E (LinearMap.exact_subtype_ker_map f)
  have hi : Function.Injective (i.baseChange E) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap i (Submodule.subtype_injective _)
  rw [LinearMap.exact_iff.mp he, ← (LinearEquiv.ofInjective _ hi).finrank_eq]
  exact Module.finrank_baseChange

/-- Rows can be indexed by all pairs of a group element and a coordinate. -/
theorem common_solution_descends {ι n : Type*} [Fintype n] (A : ι → n → L)
    (x : n → E) (hx : x ≠ 0) (h : ∀ i, ∑ j, A i j • x j = 0) :
    ∃ y : n → L, y ≠ 0 ∧ ∀ i, ∑ j, A i j * y j = 0 := by
  have hn : ∃ j, x j ≠ 0 := by
    by_contra hzero
    exact hx (funext fun j => by
      exact Classical.byContradiction fun hj => hzero ⟨j, hj⟩)
  obtain ⟨j, hj⟩ := hn
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one L hj
  refine ⟨fun k => p (x k), ?_, fun i => ?_⟩
  · intro hy
    exact one_ne_zero (hp.symm.trans (congrFun hy j))
  · simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg p (h i)

end Q473.CommonKernel
