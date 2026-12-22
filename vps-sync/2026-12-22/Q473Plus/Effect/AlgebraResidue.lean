import Mathlib

namespace Q473Plus.Effect.Degree

open Polynomial

variable {K R ι : Type} [Field K] [CommRing R] [Algebra K R]

theorem algebra_residue (r : K) (f : Polynomial K) (hf : f.eval r = 0)
    (p : ι → Polynomial R) (F : MvPolynomial ι K) :
    ((MvPolynomial.aeval p F) %ₘ f.map (algebraMap K R)).eval (algebraMap K R r) =
      MvPolynomial.aeval (fun i => (p i).eval (algebraMap K R r)) F := by
  have root : (f.map (algebraMap K R)).eval (algebraMap K R r) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hf, map_zero]
  have rem := congrArg (Polynomial.eval (algebraMap K R r))
    (Polynomial.modByMonic_add_div (MvPolynomial.aeval p F) (f.map (algebraMap K R)))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, root, zero_mul, mul_zero, add_zero] at rem
  rw [rem]
  clear rem
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C,
      IsScalarTower.algebraMap_apply K R (Polynomial R)]
    change Polynomial.eval _ (Polynomial.C (algebraMap K R a)) = _
    rw [Polynomial.eval_C]
  | add a b ha hb => rw [map_add, Polynomial.eval_add, ha, hb, map_add]
  | mul_X a i ha =>
    rw [map_mul, Polynomial.eval_mul, ha, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_X]

end Q473Plus.Effect.Degree

