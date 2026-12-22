import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Resultant.Basic

namespace Q473Plus.Effect.Degree
open Polynomial

variable {L : Type} [Field L] {e : ℕ} {f : Polynomial L}

theorem separable_iff_resultant_ne_zero (hf : f.Monic) :
    f.Separable ↔ resultant f (derivative f) ≠ 0 := by
  rw [separable_def, ← isUnit_resultant_iff_isCoprime hf, isUnit_iff_ne_zero]

theorem separable_iff_fixed_resultant_ne_zero (hf : f.Monic) (he : f.natDegree = e) :
    f.Separable ↔ resultant f (derivative f) e (e - 1) ≠ 0 := by
  subst e
  have pad : resultant f (derivative f) f.natDegree (f.natDegree - 1) =
      resultant f (derivative f) := by
    rw [← Nat.add_sub_of_le (natDegree_derivative_le f),
      resultant_add_right_deg _ _ _ _ _ le_rfl, coeff_natDegree, hf.leadingCoeff, one_pow, one_mul]
  rw [pad, separable_iff_resultant_ne_zero hf]

end Q473Plus.Effect.Degree

