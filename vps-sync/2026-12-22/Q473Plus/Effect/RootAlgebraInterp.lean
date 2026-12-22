import Q473Plus.Effect.RootInterpolation
import Mathlib.Algebra.Polynomial.Eval.Degree

namespace Q473Plus.Effect.Degree
open Polynomial

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {e : ℕ}

theorem algebra_interp (r : Fin e → K) (hr : Function.Injective r) (v : Fin e → R) :
    ∃ p : Polynomial R, p.degree < e ∧ ∀ i, p.eval (algebraMap K R (r i)) = v i := by
  choose b hb he using fun i : Fin e =>
    interpolate r hr (fun j => if i = j then (1 : K) else 0)
  refine ⟨∑ i, C (v i) * (b i).map (algebraMap K R), ?_, ?_⟩
  · rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_C_mul, coeff_map, coeff_eq_zero_of_degree_lt ((hb i).trans_le (by exact_mod_cast hm)),
      map_zero, mul_zero]
  · intro j
    rw [eval_finsetSum, Finset.sum_eq_single j]
    · rw [eval_mul,eval_C,eval_map_apply,he,if_pos rfl,map_one,mul_one]
    · intro i _ hij
      rw [eval_mul,eval_C,eval_map_apply,he,if_neg hij,map_zero,mul_zero]
    · simp

end Q473Plus.Effect.Degree

