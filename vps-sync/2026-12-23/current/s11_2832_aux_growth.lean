import Q473Plus.Effect.BigOfRatios

namespace Q473Plus.Effect.Payload
open Filter CategoryTheory AlgebraicGeometry Opposite

theorem s11_2832_aux_growth {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
    (π : X ⟶ Spec (CommRingCat.of K)) (D : X.Modules)
    (hb : bigLine π D) {d : ℕ} (dim : topologicalKrullDim X = d)
    (hd : 0 < d) (B N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ 0 < m ∧
      B * m^(d-1) < globalDimension π (linePower D m) := by
  obtain ⟨e, he, C, hg⟩ := hb
  have hed : e = d := by exact_mod_cast he.symm.trans dim
  subst e
  obtain ⟨m, hm, h⟩ := frequently_atTop.mp hg (max N (C*B+1))
  rw [← power_eq] at h
  have hbig : C * B < m := (le_max_right _ _).trans hm
  have hm0 : 0 < m := (Nat.zero_le _).trans_lt hbig
  refine ⟨m, (le_max_left _ _).trans hm, hm0, ?_⟩
  by_contra! hsmall
  have hlt : C * (B * m^(d-1)) < m^d := by
    calc
      C * (B * m^(d-1)) = C * B * m^(d-1) := (mul_assoc _ _ _).symm
      _ < m * m^(d-1) := Nat.mul_lt_mul_of_pos_right hbig (pow_pos hm0 _)
      _ = m^d := by rw [← pow_succ', Nat.sub_add_cancel hd]
  exact (not_lt_of_ge (h.trans (Nat.mul_le_mul_left C hsmall))) hlt

end Q473Plus.Effect.Payload
