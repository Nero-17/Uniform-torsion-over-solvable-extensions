import Q473Plus.Effect.HomogenizePatch
namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial

theorem patch_congruent {K : Type} [Field K] {n : ℕ} (i : Fin n)
    (p : Formula K (Fin n)) (J : Ideal (MvPolynomial (Fin n) K)) (h : X i - 1 ∈ J) :
    X i * patchForm (X (R := K)) i p - p.poly id ∈ J := by
  have hi : Ideal.Quotient.mk J (X i) = 1 := by
    simpa only [map_sub, map_one, sub_eq_zero] using (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_mul, hi, one_mul]
  induction p with
  | coeff a => rfl
  | var j => rfl
  | add a b ha hb | sub a b ha hb | mul a b ha hb =>
    simp only [patchForm, Formula.poly, map_add, map_sub, map_mul, map_pow, hi, one_pow,
      mul_one, ha, hb]

end Q473Plus.Effect.Payload
