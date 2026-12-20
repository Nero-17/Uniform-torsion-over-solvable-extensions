import Legendre473GlueBase

noncomputable section
namespace Q473.Legendre473
open MvPolynomial

private theorem prime_quadratic {K : Type*} [Field K]
    (g : MvPolynomial (Fin 1) K) (hg : constantCoeff g ≠ 0) :
    Prime (Polynomial.X ^ 2 - Polynomial.C (X 0 * g)) := by
  have hp : Prime (X 0 : MvPolynomial (Fin 1) K) := by
    apply MvPolynomial.prime_X
  have hm := Polynomial.monic_X_pow_sub_C (X 0 * g) (n := 2) (by decide)
  apply Irreducible.prime
  refine Polynomial.irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime hp.ne_zero).mpr hp) ?_ ?_ ?_ ?_ hm.isPrimitive
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    exact fun h => hp.not_isUnit (isUnit_of_dvd_one h)
  · intro n hn
    rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < 2)] at hn
    have hn' : n < 2 := by exact_mod_cast hn
    interval_cases n <;>
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_C, Ideal.mem_span_singleton]
  · rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < 2)]
    norm_num
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg (by decide : (0 : ℕ) ≠ 2),
      Polynomial.coeff_C_zero, zero_sub, dvd_neg, sq]
    intro h
    obtain ⟨u, hu⟩ := (mul_dvd_mul_iff_left hp.ne_zero).mp h
    apply hg
    rw [hu]
    simp

theorem equation_map_prime (K : Type*) [Field K] [CharZero K] (b : Bool) :
    Prime (MvPolynomial.map (algebraMap ℚ K) (equation b)) := by
  let e := (renameEquiv K (Equiv.swap (0 : Fin 2) 1)).trans
    (MvPolynomial.finSuccEquiv K 1)
  have hx : e (X 0) = Polynomial.C (X 0) := by
    simp only [e, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, Equiv.swap_apply_left]
    exact MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
  have hy : e (X 1) = Polynomial.X := by
    simp only [e, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, Equiv.swap_apply_right]
    exact MvPolynomial.finSuccEquiv_X_zero
  apply (MulEquiv.prime_iff e).mp
  cases b
  · convert prime_quadratic (K := K) ((X 0 - 1) * (X 0 - 3)) (by norm_num [map_ofNat]) using 1
    simp [equation, hx, hy, mul_assoc, map_ofNat]
  · convert prime_quadratic (K := K) ((1 - X 0) * (1 - 3 * X 0)) (by norm_num [map_ofNat]) using 1
    simp [equation, hx, hy, mul_assoc, map_ofNat]

end Q473.Legendre473
