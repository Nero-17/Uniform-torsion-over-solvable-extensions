import Mathlib

namespace Q473.CE74.Order2106
open MvPolynomial

variable {σ R : Type*} [CommRing R] (I : Ideal R) (x y : σ → R)

theorem eval_diff {N : ℕ} (h : ∀ i, x i - y i ∈ I ^ N)
    (f : MvPolynomial σ ℤ) :
    aeval x f - aeval y f ∈ I ^ N := by
  let q := Ideal.Quotient.mk (I ^ N)
  have he (i : σ) : q (x i) = q (y i) := Ideal.Quotient.eq.mpr (h i)
  apply Ideal.Quotient.eq.mp
  change q (aeval x f) = q (aeval y f)
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, aeval_X, hf, he]

theorem preserve (f : MvPolynomial σ ℤ) {N t : ℕ}
    (h : ∀ i, x i - y i ∈ I ^ N) (ht : t < N)
    (lo : aeval x f ∈ I ^ t) (hi : aeval x f ∉ I ^ (t+1)) :
    aeval y f ∈ I ^ t ∧ aeval y f ∉ I ^ (t+1) := by
  have d := eval_diff I x y h f
  have d₁ : aeval x f - aeval y f ∈ I ^ (t+1) := Ideal.pow_le_pow_right ht d
  constructor
  · have d₀ : aeval x f - aeval y f ∈ I ^ t := Ideal.pow_le_pow_right ht.le d
    simpa only [sub_sub_cancel] using (I ^ t).sub_mem lo d₀
  · intro hy
    exact hi (by simpa only [sub_add_cancel] using (I ^ (t+1)).add_mem d₁ hy)

theorem precision (f : MvPolynomial σ ℤ) {c T t : ℕ}
    (hc : 1 ≤ c) (ht : t ≤ T)
    (h : ∀ i, x i - y i ∈ I ^ (20*c*(T+1)))
    (lo : aeval x f ∈ I ^ t) (hi : aeval x f ∉ I ^ (t+1)) :
    aeval y f ∈ I ^ t ∧ aeval y f ∉ I ^ (t+1) := by
  apply preserve I x y f h _ lo hi
  have hmul := Nat.mul_le_mul_right (T+1) (show 1 ≤ 20*c by omega)
  omega

end Q473.CE74.Order2106
#print axioms Q473.CE74.Order2106.precision
