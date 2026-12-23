import Mathlib

namespace Q473.S08.Conditional2163
open Polynomial
open scoped BigOperators

variable {R : Type*} [CommRing R]

private theorem split_diff {ι : Type*} (s : Finset ι) (a : ι → R) (d : R)
    (ha : ∀ i, d ∣ a i) :
    C d ∣ (X : R[X]) ^ s.card - ∏ i ∈ s, (X - C (a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, pow_succ']
    have h : C d ∣ C (a i) := map_dvd C (ha i)
    convert dvd_add (dvd_mul_of_dvd_right ih X)
      (dvd_mul_of_dvd_left h (∏ k ∈ s, (X - C (a k)))) using 1
    ring

-- In integral coordinates, divisibility of an endomorphism bounds its image
-- on the entire lattice, with one common quotient matrix.
theorem power_bound {r : ℕ} (T : Matrix (Fin r) (Fin r) R) (ℓ : R)
    (a : Fin r → R) (hs : T.charpoly = ∏ i, (X - C (a i)))
    (ha : ∀ i, ℓ ^ 2 ∣ a i) :
    (∀ i : ℕ, i < r → ℓ ^ 2 ∣ T.charpoly.coeff i) ∧
    ∀ j : ℕ, ∃ B : Matrix (Fin r) (Fin r) R, T ^ j = ℓ ^ (2 * (j / r)) • B := by
  have hd : C (ℓ ^ 2) ∣ (X : R[X]) ^ r - T.charpoly := by
    rw [hs]
    simpa using split_diff Finset.univ a (ℓ ^ 2) ha
  obtain ⟨q, hq⟩ := hd
  constructor
  · intro i hi
    have e := congrArg (fun p : R[X] => p.coeff i) hq
    simp only [coeff_sub, coeff_X_pow, ite_eq_right (Nat.ne_of_lt hi),
      zero_sub, coeff_C_mul] at e
    exact dvd_neg.mp ⟨q.coeff i, e⟩
  · have ht : T ^ r = (ℓ ^ 2) • (aeval T q) := by
      have e := congrArg (aeval T) hq
      rw [map_sub, map_pow, aeval_X, Matrix.aeval_self_charpoly, sub_zero,
        map_mul, aeval_C] at e
      simpa only [Algebra.smul_def] using e
    intro j
    refine ⟨T ^ (j % r) * (aeval T q) ^ (j / r), ?_⟩
    calc
      T ^ j = T ^ (j % r + r * (j / r)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, ht, _root_.smul_pow, mul_smul_comm, pow_mul ℓ]

end Q473.S08.Conditional2163
