import Q473StrataOpenMap24
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open MvPolynomial
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {K B T : Type} [Field K]

theorem chartOpenUnit24 (E : List (MvPolynomial (B ⊕ T) K)) (q g : MvPolynomial (B ⊕ T) K) :
    IsUnit (chartOpenMap24 E q g (Ideal.Quotient.mk (chartIdeal E g) (rename some q))) := by
  rw [chartOpenMap_rename24]
  let m := Ideal.Quotient.mk (chartIdeal E (q*g))
  have rel : m (X none * rename some (q*g) - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl rfl))
  rw [map_sub m, map_mul m, map_one m, sub_eq_zero, map_mul (rename some), map_mul m] at rel
  refine isUnit_of_mul_eq_one (m (rename some q)) (m (X none) * m (rename some g)) ?_
  change m (rename some q) * (m (X none) * m (rename some g)) = 1
  rw [mul_left_comm]
  exact rel

theorem chartOpenMap_some24 (E : List (MvPolynomial (B ⊕ T) K)) (q g : MvPolynomial (B ⊕ T) K)
    (i : B ⊕ T) :
    chartOpenMap24 E q g (Ideal.Quotient.mk (chartIdeal E g) (X (some i))) =
      Ideal.Quotient.mk (chartIdeal E (q*g)) (X (some i)) := by
  simpa only [rename_X] using chartOpenMap_rename24 E q g (X i)

#print axioms chartOpenUnit24
end Q473Plus.Effect.FiniteProof.Strat23Support

