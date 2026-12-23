import Mathlib

namespace Q473.CE74.Swap17671EvalOne
open Polynomial
noncomputable section

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

def F (k : Type*) [Field k] (g : ℕ) : k[X] :=
  X * ∏ m ∈ Finset.Icc 2 (2 * g), (((m : k[X]) * X) ^ 2 - 1)

theorem map_F (g : ℕ) : (F K g).map (algebraMap K L) = F L g := by
  simp only [F, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_prod,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_natCast, Polynomial.map_one]

theorem eval_one (g : ℕ) :
    algebraMap K L ((F K g).eval 1) = (F L g).eval 1 := by
  rw [← Polynomial.eval_map_apply, map_one, map_F]

theorem eval_one_ne_zero (g : ℕ) (h : (F K g).eval 1 ≠ 0) :
    (F L g).eval 1 ≠ 0 := by
  rw [← eval_one K L g]
  intro hz
  apply h
  apply (algebraMap K L).injective
  rw [map_zero, hz]

#print axioms eval_one
#print axioms eval_one_ne_zero

end
end Q473.CE74.Swap17671EvalOne
