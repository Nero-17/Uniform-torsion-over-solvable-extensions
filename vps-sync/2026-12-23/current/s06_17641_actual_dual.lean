import Mathlib

namespace Q473.ActualDual17641
open scoped TensorProduct
open Module

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype I] [DecidableEq I]
  (L : Type*) [Field L] [Algebra K L]
  {E : Subalgebra K (Module.End K V)} (e : Basis I K E) (d : I → E)
  (dual : ∀ i j, LinearMap.trace K V ((e i).val * (d j).val) =
    if i = j then 1 else 0)

include dual in
theorem pairing (i j : I) :
    LinearMap.trace L (L ⊗[K] V) ((e i).val.baseChange L * (d j).val.baseChange L) =
      if i = j then 1 else 0 := by
  have prod : (e i).val.baseChange L * (d j).val.baseChange L =
      ((e i).val * (d j).val).baseChange L := by rw [LinearMap.baseChange_mul]
  rw [prod, LinearMap.trace_baseChange, dual]
  split <;> simp

private theorem trace_indep {F B J : Type*} [Field F] [Ring B] [Algebra F B]
    [Fintype J] [DecidableEq J] (t : B →ₗ[F] F) (x y : J → B)
    (h : ∀ i j, t (x i * y j) = if i = j then 1 else 0) :
    LinearIndependent F x := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have hz := congrArg (fun b : B => t (b * y j)) hc
  simpa [Finset.sum_mul, smul_mul_assoc, h] using hz

include dual in
theorem independent :
    LinearIndependent L (fun i => (e i).val.baseChange L) := by
  exact trace_indep (LinearMap.trace L (L ⊗[K] V))
    (fun i => (e i).val.baseChange L) (fun j => (d j).val.baseChange L)
    (pairing L e d dual)

noncomputable def extendedBasis :
    Basis I L (Submodule.span L (Set.range fun i => (e i).val.baseChange L)) :=
  Basis.span (independent L e d dual)

include dual in
theorem extendedBasis_val (i : I) :
    (extendedBasis L e d dual i).val = (e i).val.baseChange L := by
  simp [extendedBasis, Basis.span_apply]

theorem dual_mem (j : I) :
    (d j).val.baseChange L ∈
      Submodule.span L (Set.range fun i => (e i).val.baseChange L) := by
  have h : ∑ i, e.repr (d j) i • (e i).val = (d j).val := by
    have hh := congrArg E.val (e.sum_repr (d j))
    simp only [map_sum, map_smul] at hh
    exact hh
  refine (Submodule.mem_span_range_iff_exists_fun L).mpr
    ⟨fun i => algebraMap K L (e.repr (d j) i), ?_⟩
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a v =>
    conv_rhs => rw [← h]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
      TensorProduct.tmul_sum, IsScalarTower.algebraMap_smul L, TensorProduct.tmul_smul]

end Q473.ActualDual17641
