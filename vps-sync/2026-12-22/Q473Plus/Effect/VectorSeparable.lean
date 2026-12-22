import Q473Plus.Effect.EquationTensor

namespace Q473Plus.Effect.Degree
open Polynomial
variable {k K J : Type} [Field k] [Field K] [Algebra k K] {e : ℕ}

noncomputable def monicOfVector (a : Fin e → k) : Polynomial k :=
  X ^ e + vectorPoly a

theorem monicOfVector_monic (a : Fin e → k) : (monicOfVector a).Monic :=
  monic_X_pow_add (degree_sum_fin_lt a)

theorem monicOfVector_degree (a : Fin e → k) : (monicOfVector a).natDegree = e := by
  rw [monicOfVector, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt a

theorem monicOfVector_coeff (a : Fin e → k) (i : Fin e) :
    (monicOfVector a).coeff i.val = a i := by
  rw [monicOfVector, coeff_add, coeff_X_pow, vectorPoly_coeff_fin]
  simp [i.isLt.ne]

theorem monicOfVector_separable (a : Fin e → k) (z : J × Fin e → K)
    (h : MvPolynomial.aeval (Sum.elim (algebraMap k K ∘ a) z) (separableOpen k J e) ≠ 0) :
    (monicOfVector a).Separable := by
  let p := fun j : J => vectorPoly (fun i : Fin e => z (j,i))
  have code : encodeFibre e ((monicOfVector a).map (algebraMap k K)) p =
      Sum.elim (algebraMap k K ∘ a) z := by
    funext u
    cases u with
    | inl i => simp [encodeFibre, coeff_map, monicOfVector_coeff]
    | inr u => exact vectorPoly_coeff_fin (fun i => z (u.1,i)) u.2
  apply (separable_map (algebraMap k K)).mp
  apply (open_criterion (K := k) _ ((monicOfVector_monic a).map (algebraMap k K))
    (((monicOfVector_monic a).natDegree_map _).trans (monicOfVector_degree a)) p).mp
  rw [code]
  exact h

end Q473Plus.Effect.Degree
