import SearchRootUnivariate
namespace Q473Plus.Effect.FiniteProof.Extend19
open Polynomial
theorem degree_cancel_top {R : Type} [CommRing R] [Nontrivial R]
    (p q : Polynomial R) {d n : ℕ} (hq : q.Monic)
    (hdeg : q.natDegree = d) (hn : d ≤ n)
    (hp : p.degree < ↑(n + 1)) :
    (p - q * (C (p.coeff n) * X ^ (n - d))).degree < ↑n := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_sub, ← mul_assoc, mul_comm q (C (p.coeff n))]
  have he : m = (m - (n - d)) + (n - d) := by omega
  conv_lhs =>
    rhs
    rw [he, coeff_mul_X_pow, coeff_C_mul]
  by_cases h : m = n
  · subst m
    rw [show n - (n - d) = q.natDegree by omega,
      show q.coeff q.natDegree = 1 from hq.leadingCoeff, mul_one, sub_self]
  · have hnm : n + 1 ≤ m := by omega
    have hpm : p.coeff m = 0 :=
      coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hp (WithBot.coe_le_coe.mpr hnm))
    have hqm : q.coeff (m - (n - d)) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hpm, hqm, mul_zero, sub_self]

#print axioms degree_cancel_top
end Q473Plus.Effect.FiniteProof.Extend19
