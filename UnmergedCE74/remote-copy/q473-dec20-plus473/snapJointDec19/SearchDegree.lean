import SearchExpand

namespace Q473Plus.Effect.FiniteProof
open Atlas Polynomial
variable {R I F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

theorem coeffPoly_last (c : R → F) (x : I → Ω) (u : List (Formula R I))
    (a : Formula R I) :
    (coeffPoly c x (u ++ [a])).natDegree ≤ u.length ∧
    (coeffPoly c x (u ++ [a])).coeff u.length = MvPolynomial.aeval x (a.poly c) := by
  induction u with
  | nil =>
    simp only [List.nil_append,List.length_nil,coeffPoly,mul_zero,add_zero,
      natDegree_C,coeff_C_zero,le_refl,and_self]
  | cons b u ih =>
    rw [List.cons_append,List.length_cons,coeffPoly]
    constructor
    · apply (natDegree_add_le _ _).trans
      apply max_le
      · rw [natDegree_C]
        exact Nat.zero_le _
      · apply (natDegree_mul_le).trans
        rw [natDegree_X,add_comm]
        exact Nat.add_le_add_right ih.1 1
    · rw [coeff_add,coeff_X_mul,ih.2]
      rw [coeff_C]
      simp

theorem coeffPoly_degree (c : R → F) (x : I → Ω) (u : List (Formula R I))
    (a : Formula R I) (ha : MvPolynomial.aeval x (a.poly c) ≠ 0) :
    coeffPoly c x (u ++ [a]) ≠ 0 ∧
    (coeffPoly c x (u ++ [a])).natDegree = u.length ∧
    (coeffPoly c x (u ++ [a])).leadingCoeff = MvPolynomial.aeval x (a.poly c) := by
  obtain ⟨le,last⟩ := coeffPoly_last c x u a
  have ne : (coeffPoly c x (u ++ [a])).coeff u.length ≠ 0 := last.symm ▸ ha
  have deg := le.antisymm (le_natDegree_of_ne_zero ne)
  refine ⟨?_,deg,?_⟩
  · intro h
    exact ne (by rw [h,coeff_zero])
  · rw [leadingCoeff,deg,last]

theorem coeffPoly_degree_of_eq (c : R → F) (x : I → Ω) (q u : List (Formula R I))
    (a : Formula R I) (heq : q = u ++ [a]) (ha : MvPolynomial.aeval x (a.poly c) ≠ 0) :
    coeffPoly c x q ≠ 0 ∧ (coeffPoly c x q).natDegree = u.length ∧
    (coeffPoly c x q).leadingCoeff = MvPolynomial.aeval x (a.poly c) := by
  subst q
  exact coeffPoly_degree c x u a ha

#print axioms coeffPoly_degree
end Q473Plus.Effect.FiniteProof
