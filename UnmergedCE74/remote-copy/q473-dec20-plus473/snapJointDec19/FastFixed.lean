import Mathlib

namespace Q473

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

theorem matrix_fixed_mod_pow {M a : Matrix ι ι R} {p : R} {r h : ℕ}
    (depth : M - 1 = p ^ (r * 2 ^ h) • a) (v : ι → R) (i : ι) :
    p ^ (r * 2 ^ h) ∣ M.mulVec v i - v i := by
  refine ⟨a.mulVec v i, ?_⟩
  have e := congrArg (fun B : Matrix ι ι R => B.mulVec v i) depth
  simpa only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] using e

end Q473
