import Mathlib

namespace Q473.Contraction17671
open scoped TensorProduct

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

theorem tt (a b : Module.End K V) :
    LinearMap.trace K (V ⊗[K] V) (TensorProduct.map a b) =
      LinearMap.trace K V a * LinearMap.trace K V b :=
  LinearMap.trace_tensorProduct' a b

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Subalgebra K (Module.End K V))

noncomputable def tr : E →ₗ[K] K :=
  (LinearMap.trace K V).comp E.val.toLinearMap

theorem reconstruct (e : Module.Basis ι K E) (d : ι → E)
    (dual : ∀ i j, tr E (e i * d j) = if i = j then 1 else 0) (x : E) :
    (∑ i, tr E (x * d i) • e i) = x := by
  have coord (j : ι) : tr E (x * d j) = e.repr x j := by
    calc
      tr E (x * d j) = tr E ((∑ i, e.repr x i • e i) * d j) := by rw [e.sum_repr]
      _ = e.repr x j := by
        simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul, dual]
        simp [mul_ite]
  simp_rw [coord]
  exact e.sum_repr x

theorem contraction (e : Module.Basis ι K E) (d : ι → E)
    (dual : ∀ i j, tr E (e i * d j) = if i = j then 1 else 0)
    (p : E) (hp : p * p = p) (ht : tr E p = 1) :
    let S := ∑ i, TensorProduct.map (e i).val (d i).val
    LinearMap.trace K (V ⊗[K] V) (TensorProduct.map p.val p.val * S) =
      LinearMap.trace K V (p.val * p.val) ∧ LinearMap.trace K V (p.val * p.val) = 1 := by
  intro S
  have h := congrArg (fun x : E => tr E (p * x)) (reconstruct E e d dual p)
  change tr E (p * ∑ i, tr E (p * d i) • e i) = tr E (p * p) at h
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul] at h
  constructor
  · unfold S
    rw [Finset.mul_sum, map_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro i _
    rw [← TensorProduct.map_mul, tt]
    exact mul_comm (tr E (p * e i)) (tr E (p * d i))
  · change tr E (p * p) = 1
    rw [hp, ht]

end Q473.Contraction17671

