import Mathlib
open Polynomial
namespace Q473.CE74.Ray
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R]

def logN (N : ℕ) (z : R) : R :=
  -∑ k ∈ Finset.range N, algebraMap ℚ R ((k+1 : ℚ)⁻¹) * (1-z)^(k+1)

def pathLog (N : ℕ) (z : R[X]) : R[X] :=
  -∑ k ∈ Finset.range N, C (algebraMap ℚ R ((k+1 : ℚ)⁻¹)) * (1-z)^(k+1)

lemma atPoint (N : ℕ) (z : R[X]) (t : R) :
    (pathLog N z).eval t = logN N (z.eval t) := by
  simp only [pathLog, logN, eval_neg, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_one]

lemma diff (N : ℕ) (z : R[X]) :
    derivative (pathLog N z) * z = (1 - (1-z)^N) * derivative z := by
  induction N with
  | zero => simp only [pathLog, Finset.range_zero, Finset.sum_empty, neg_zero, map_zero, zero_mul, pow_zero, sub_self]
  | succ n ih =>
    have cancel : C (algebraMap ℚ R ((n+1 : ℚ)⁻¹)) * C (n+1 : R) = 1 := by
      have h := congrArg (algebraMap ℚ R) (inv_mul_cancel₀ (show (n+1 : ℚ) ≠ 0 by positivity))
      rw [← map_mul]
      simp only [map_mul, map_add, map_natCast, map_one] at h
      rw [h, map_one]
    unfold pathLog at *
    rw [Finset.sum_range_succ, neg_add, map_add, add_mul, ih,
      map_neg, derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow_succ,
      derivative_sub, derivative_one, ← mul_assoc (C _) (_ * _), ← mul_assoc (C _) (C _), cancel, pow_succ (1-z) n]
    ring

lemma product (N : ℕ) (x y : R[X]) (hx : (1-x)^N = 0) (hy : (1-y)^N = 0)
    (hz : (1-x*y)^N = 0) (x0 : x.eval 0 = 1) (y0 : y.eval 0 = 1) :
    logN N ((x.eval 1)*(y.eval 1)) = logN N (x.eval 1) + logN N (y.eval 1) := by
  letI := HasUniqueDiv.of_module_rat R
  have dx := diff N x
  have dy := diff N y
  have dz := diff N (x*y)
  rw [hx, sub_zero, one_mul] at dx
  rw [hy, sub_zero, one_mul] at dy
  rw [hz, sub_zero, one_mul, derivative_mul] at dz
  have u : IsUnit (x*y) := by
    simpa using (show IsNilpotent (1-x*y) from ⟨N,hz⟩).isUnit_one_sub
  let q := pathLog N (x*y) - (pathLog N x + pathLog N y)
  have hq : derivative q = 0 := by
    apply u.mul_left_inj.mp
    unfold q
    rw [map_sub, map_add, sub_mul, dz, zero_mul, ← dx, ← dy]
    ring
  have h := eq_C_of_derivative_eq_zero hq
  have e : q.eval 1 = q.eval 0 := by rw [h, eval_C, eval_C]
  have l : logN N (1 : R) = 0 := by simp [logN]
  unfold q at e
  simp only [eval_sub, eval_add, atPoint, eval_mul, x0, y0, one_mul, l, add_zero, sub_zero] at e
  exact sub_eq_zero.mp e

lemma mulMem (J : Ideal R) {x y : R} (hx : 1-x ∈ J) (hy : 1-y ∈ J) :
    1-x*y ∈ J := by
  rw [show 1-x*y = (1-x)+x*(1-y) by ring]
  exact J.add_mem hx (J.mul_mem_left _ hy)

theorem weighted {ι : Type*} (J : Ideal R) (N : ℕ) (hn : J^N = ⊥)
    (x : ι → R) (hx : ∀ i, 1-x i ∈ J) (m : ι → ℕ) (s : Finset ι) :
    logN N (∏ i ∈ s, x i ^ m i) = ∑ i ∈ s, m i • logN N (x i) := by
  classical
  let L := J.map (C : R →+* R[X])
  have kill (p : R[X]) (h : 1-p ∈ L) : (1-p)^N = 0 := by
    have h' : (1-p)^N ∈ L^N := Ideal.pow_mem_pow h N
    unfold L at h'
    rw [← Ideal.map_pow, hn, Ideal.map_bot] at h'
    exact Ideal.mem_bot.mp h'
  let P := fun i => 1-X*C (1-x i)
  have pm (i : ι) : 1-P i ∈ L := by
    unfold P
    rw [sub_sub_cancel]
    exact L.mul_mem_left _ (Ideal.mem_map_of_mem _ (hx i))
  have p0 (i : ι) : (P i).eval 0 = 1 := by simp [P]
  have p1 (i : ι) : (P i).eval 1 = x i := by simp [P]
  have mul (p q : R[X]) (hp : 1-p ∈ L) (hq : 1-q ∈ L)
      (a : p.eval 0 = 1) (b : q.eval 0 = 1) :=
    product N p q (kill _ hp) (kill _ hq) (kill _ (mulMem L hp hq)) a b
  have pw (i : ι) (n : ℕ) :
      1-(P i)^n ∈ L ∧ logN N (x i ^ n) = n • logN N (x i) := by
    induction n with
    | zero => simp [logN]
    | succ n ih =>
      rw [pow_succ, pow_succ, succ_nsmul]
      refine ⟨mulMem L ih.1 (pm i), ?_⟩
      have a := mul _ _ ih.1 (pm i) (by simp [p0]) (p0 i)
      simpa only [eval_pow, p1, ih.2] using a
  have total (t : Finset ι) : 1-(∏ i ∈ t, P i ^ m i) ∈ L ∧
      logN N (∏ i ∈ t, x i ^ m i) = ∑ i ∈ t, m i • logN N (x i) := by
    induction t using Finset.induction_on with
    | empty => simp [logN]
    | @insert i t hit ih =>
      rw [Finset.prod_insert hit, Finset.prod_insert hit, Finset.sum_insert hit]
      refine ⟨mulMem L (pw i (m i)).1 ih.1, ?_⟩
      have a := mul _ _ (pw i (m i)).1 ih.1 (by simp [p0]) (by simp [eval_prod,p0])
      simpa only [eval_prod, eval_pow, p1, (pw i (m i)).2, ih.2] using a
  exact (total s).2
end
end Q473.CE74.Ray
#print axioms Q473.CE74.Ray.weighted
