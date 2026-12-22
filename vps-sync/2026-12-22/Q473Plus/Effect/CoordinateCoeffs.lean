import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Algebra.Polynomial.Degree.Operations

namespace Q473Plus.Effect.Degree
open Polynomial

theorem coordinate_coeffs {R : Type} [CommRing R] {e : ℕ} (p : Polynomial R)
    (hp : p.degree < e) :
    (∑ i : Fin e, C (p.coeff i.val) * X ^ i.val) = p := by
  by_cases h : p = 0
  · simp [h]
  rw [degree_eq_natDegree h, Nat.cast_lt] at hp
  rw [Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X ^ i) e]
  refine Eq.trans ?_ p.as_sum_range_C_mul_X_pow.symm
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hp))
  intro i _ hi
  have lt : p.natDegree < i := Nat.le_of_not_gt (mt Finset.mem_range.mpr hi)
  rw [coeff_eq_zero_of_natDegree_lt lt, map_zero, zero_mul]

end Q473Plus.Effect.Degree

