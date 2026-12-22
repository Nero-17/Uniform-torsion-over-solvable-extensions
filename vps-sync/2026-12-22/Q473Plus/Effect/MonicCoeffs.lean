import Mathlib.Algebra.Polynomial.Monic

namespace Q473Plus.Effect.Degree
open Polynomial

theorem monic_coeffs {R : Type} [Field R] {e : ℕ} (p : Polynomial R)
    (hm : p.Monic) (hd : p.natDegree = e) :
    X ^ e + (∑ i : Fin e, C (p.coeff i.val) * X ^ i.val) = p := by
  subst e
  apply Polynomial.ext
  intro n
  simp only [coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases h : n < p.natDegree
  · rw [Finset.sum_eq_single (⟨n, h⟩ : Fin p.natDegree)]
    · simp [h.ne, h.ne']
    · intro i _ hi
      exact if_neg (fun he => hi (Fin.ext he.symm))
    · simp
  · have hz : (∑ i : Fin p.natDegree, if n = i.val then p.coeff i.val else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (ne_of_gt (lt_of_lt_of_le i.isLt (le_of_not_gt h)))
    rw [hz]
    rw [add_zero]
    rcases (le_of_not_gt h).eq_or_lt with he | he
    · subst n
      rw [if_pos rfl]
      exact (show p.coeff p.natDegree = 1 from hm).symm
    · simp [he.ne, he.ne', coeff_eq_zero_of_natDegree_lt he]

end Q473Plus.Effect.Degree

