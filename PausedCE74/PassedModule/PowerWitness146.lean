import Mathlib
namespace Cartier473
variable {R : Type*} [CommRing R]

theorem pairPower146 (I : Ideal R) (N : ℕ) (a b c : R)
    (ha : a ∈ I) (hb : b ∈ I) :
    a ^ N * b ^ N * c ∈ I ^ (2 * N) := by
  rw [two_mul, pow_add, mul_comm _ c]
  exact (I ^ N * I ^ N).mul_mem_left c
    (Ideal.mul_mem_mul (Ideal.pow_mem_pow ha N) (Ideal.pow_mem_pow hb N))

theorem sumPower146 {κ : Type*} (I : Ideal R) (N : ℕ) (s : Finset κ)
    (a b c : κ → R) (ha : ∀ j ∈ s, a j ∈ I) (hb : ∀ j ∈ s, b j ∈ I) :
    (∑ j ∈ s, a j ^ N * b j ^ N * c j) ∈ I ^ (2 * N) := by
  apply Submodule.sum_mem
  intro j hj
  exact pairPower146 I N _ _ _ (ha j hj) (hb j hj)

theorem restrictPower146 {B : Type*} [CommRing B] (f : R →+* B) (J : Ideal R)
    (K : Ideal B) (hk : Ideal.map f J = K) (n : ℕ) (x y : R) (h : x - y ∈ J ^ n) :
    f x - f y ∈ K ^ n := by
  rw [← map_sub, ← hk, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem f h

theorem congrPower146 (K : Ideal R) {a b : R} (h : a - b ∈ K) (m : ℕ) :
    a ^ m - b ^ m ∈ K := by
  have e : Ideal.Quotient.mk K a = Ideal.Quotient.mk K b := Ideal.Quotient.eq.mpr h
  apply Ideal.Quotient.eq.mp
  rw [map_pow, map_pow, e]
end Cartier473
