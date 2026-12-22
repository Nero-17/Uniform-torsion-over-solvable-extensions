import Mathlib

namespace Q473Plus.Cad
open MvPolynomial

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

theorem aeval_ratio_mem (K : IntermediateField k F) (x : ι → F) (b : ι)
    (hx : ∀ i, x i / x b ∈ K) (P : MvPolynomial ι k) :
    MvPolynomial.aeval (fun i => x i / x b) P ∈ K := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      simpa only [MvPolynomial.aeval_C] using K.algebraMap_mem a
  | add p q hp hq =>
      rw [map_add]
      exact K.add_mem hp hq
  | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact K.mul_mem hp (hx i)

theorem homogeneous_ratio_mem (K : IntermediateField k F) (x : ι → F) (b : ι)
    (hx : ∀ i, x i / x b ∈ K) (P : MvPolynomial ι k) {n : ℕ}
    (hP : P.IsHomogeneous n) :
    aeval x P / (x b)^n ∈ K := by
  classical
  have he : aeval (fun i => x i / x b) P = aeval x P / (x b)^n := by
    rw [P.as_sum, map_sum, map_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd
    have hdeg := hP (mem_support_iff.mp hd)
    have hsum : ∑ i ∈ d.support, d i = n := by
      change (∑ i ∈ d.support, d i • (1 : ι → ℕ) i) = n at hdeg
      simpa using hdeg
    rw [aeval_monomial, aeval_monomial]
    simp only [Finsupp.prod, div_pow, Finset.prod_div_distrib,
      Finset.prod_pow_eq_pow_sum, hsum, mul_div_assoc]
  rw [← he]
  exact aeval_ratio_mem K x b hx P

end Q473Plus.Cad
