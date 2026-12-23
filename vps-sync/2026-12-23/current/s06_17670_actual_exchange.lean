import Mathlib

namespace Q473.Dual17670

theorem reconstruct {k A ι : Type*} [Field k] [Ring A] [Algebra k A]
    [Fintype ι] [DecidableEq ι]
    (tr : A →ₗ[k] k) (cyc : ∀ a b, tr (a * b) = tr (b * a))
    (e : Module.Basis ι k A) (d : ι → A)
    (dual : ∀ i j, tr (e i * d j) = if i = j then 1 else 0) (x : A) :
    (∑ i, tr (x * d i) • e i) = x ∧ (∑ i, tr (e i * x) • d i) = x := by
  have coord (y : A) (j : ι) : tr (y * d j) = e.repr y j := by
    calc
      tr (y * d j) = tr ((∑ i, e.repr y i • e i) * d j) := by
        rw [e.sum_repr]
      _ = e.repr y j := by
        simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul, dual]
        simp [mul_ite]
  have first (y : A) : (∑ i, tr (y * d i) • e i) = y := by
    simp_rw [coord]
    exact e.sum_repr y
  refine ⟨first x, ?_⟩
  apply e.repr.injective
  ext j
  rw [← coord, ← coord]
  calc
    _ = ∑ i, tr (e i * x) * tr (d i * d j) := by
      simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
    _ = tr ((∑ i, tr (d j * d i) • e i) * x) := by
      simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [cyc (d i) (d j), mul_comm]
    _ = tr (x * d j) := by rw [first, cyc]

end Q473.Dual17670

-- K can be the extended field. The two reconstruction identities express
-- trace duality in the two orders, including nondegeneracy.
theorem traceDualExchange17670
    {K A B ι : Type*} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    [Fintype ι] (tr : A →ₗ[K] K) (cyc : ∀ x y, tr (x * y) = tr (y * x))
    (T : A →ₗ[K] A →ₗ[K] B)
    (tm : ∀ a b c d, T a b * T c d = T (a * c) (b * d))
    (e d : ι → A)
    (left : ∀ x, ∑ i, tr (x * d i) • e i = x)
    (right : ∀ x, ∑ i, tr (x * e i) • d i = x)
    (S : B) (hs : S = ∑ i, T (e i) (d i)) (a : A) :
    T a 1 * S = S * T 1 a ∧ T 1 a * S = S * T a 1 := by
  have expand (x y : A) :
      T x y = ∑ j, tr (x * d j) • T (e j) y := by
    have h := congrArg (fun z : A => T z y) (left x)
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at h
    exact h.symm
  rw [hs]
  simp only [Finset.mul_sum, Finset.sum_mul, tm, one_mul, mul_one]
  constructor
  · calc
      _ = ∑ i, ∑ j, tr (a * e i * d j) • T (e j) (d i) :=
        Finset.sum_congr rfl fun i _ => expand (a * e i) (d i)
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h := congrArg (T (e j)) (right (d j * a))
        rw [map_sum] at h
        simp only [map_smul] at h
        refine Eq.trans ?_ h
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [cyc (a * e i) (d j), ← mul_assoc]
  · symm
    calc
      _ = ∑ i, ∑ j, tr (e i * a * d j) • T (e j) (d i) :=
        Finset.sum_congr rfl fun i _ => expand (e i * a) (d i)
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h := congrArg (T (e j)) (right (a * d j))
        rw [map_sum] at h
        simp only [map_smul] at h
        refine Eq.trans ?_ h
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc (e i), cyc (e i) (a * d j)]

namespace Q473.Actual17670
open scoped TensorProduct
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  (E : Subalgebra K (Module.End K V))

private theorem onPure {f g : Module.End K (V ⊗[K] V)}
    (h : ∀ x y : V, f (x ⊗ₜ[K] y) = g (x ⊗ₜ[K] y)) : f = g := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul x y => exact h x y
  | add x y hx hy => rw [map_add, map_add, hx, hy]

noncomputable def T : E →ₗ[K] E →ₗ[K] Module.End K (V ⊗[K] V) :=
  LinearMap.mk₂ K (fun a b : E => TensorProduct.map a.val b.val)
    (by
      intro a b c
      apply onPure
      intro x y
      rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.map_tmul]
      change (a.val x + b.val x) ⊗ₜ[K] c.val y = _
      rw [TensorProduct.add_tmul])
    (by
      intro r a b
      apply onPure
      intro x y
      rw [LinearMap.smul_apply, TensorProduct.map_tmul, TensorProduct.map_tmul]
      change (r • a.val x) ⊗ₜ[K] b.val y = r • (a.val x ⊗ₜ[K] b.val y)
      rw [TensorProduct.smul_tmul'])
    (by
      intro a b c
      apply onPure
      intro x y
      rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.map_tmul]
      change a.val x ⊗ₜ[K] (b.val y + c.val y) = _
      rw [TensorProduct.tmul_add])
    (by
      intro r a b
      apply onPure
      intro x y
      rw [LinearMap.smul_apply, TensorProduct.map_tmul, TensorProduct.map_tmul]
      change a.val x ⊗ₜ[K] (r • b.val y) = r • (a.val x ⊗ₜ[K] b.val y)
      rw [TensorProduct.tmul_smul])

theorem tm (a b c d : E) : T E a b * T E c d = T E (a * c) (b * d) := by
  apply onPure
  intro x y
  change TensorProduct.map a.val b.val (TensorProduct.map c.val d.val (x ⊗ₜ[K] y)) =
    TensorProduct.map (a * c).val (b * d).val (x ⊗ₜ[K] y)
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]
  rfl

variable [FiniteDimensional K V] [Fintype ι] [DecidableEq ι]

theorem actual_exchange (e : Module.Basis ι K E) (d : ι → E)
    (dual : ∀ i j, LinearMap.trace K V ((e i).val * (d j).val) =
      if i = j then 1 else 0) :
    let S := ∑ i, TensorProduct.map (e i).val (d i).val
    ∀ a : E,
      TensorProduct.map a.val (1 : Module.End K V) * S =
        S * TensorProduct.map (1 : Module.End K V) a.val ∧
      TensorProduct.map (1 : Module.End K V) a.val * S =
        S * TensorProduct.map a.val (1 : Module.End K V) := by
  let tr : E →ₗ[K] K := (LinearMap.trace K V).comp E.val.toLinearMap
  have cyc (x y : E) : tr (x * y) = tr (y * x) :=
    LinearMap.trace_mul_comm K x.val y.val
  have recov := Q473.Dual17670.reconstruct tr cyc e d dual
  have right (x : E) : ∑ i, tr (x * e i) • d i = x := by
    exact (Finset.sum_congr rfl (fun i _ => congrArg (fun r : K => r • d i)
      (cyc x (e i)))).trans (recov x).2
  intro S a
  exact traceDualExchange17670 tr cyc (T E) (tm E) e d (fun x => (recov x).1)
    right S rfl a

#print axioms actual_exchange
end Q473.Actual17670
