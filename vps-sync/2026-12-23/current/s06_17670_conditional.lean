import Mathlib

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
