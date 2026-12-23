import Mathlib

namespace Q473.PairIndex839

variable {R O : Type*} [CommRing R] [AddCommGroup O] [Module R O]
    (B C : Submodule R O) (e : (O × O) ≃ₗ[R] (O × O))
    (P : Submodule R (O × O))

theorem pair_index (h : (B.prod C).map e.toLinearMap ≤ P) :
    Nat.card ((O × O) ⧸ P) *
      ((B.prod C).map e.toLinearMap).toAddSubgroup.relIndex P.toAddSubgroup =
    Nat.card (O ⧸ B) * Nat.card (O ⧸ C) := by
  let M := (B.prod C).map e.toLinearMap
  let f : (O × O) →ₗ[R] ((O ⧸ B) × (O ⧸ C)) :=
    (B.mkQ.prodMap C.mkQ).comp e.symm.toLinearMap
  have sur : Function.Surjective f := by
    rintro ⟨u, v⟩
    obtain ⟨x, rfl⟩ := B.mkQ_surjective u
    obtain ⟨y, rfl⟩ := C.mkQ_surjective v
    refine ⟨e (x, y), ?_⟩
    change (B.mkQ (e.symm (e (x, y))).1, C.mkQ (e.symm (e (x, y))).2) = _
    rw [e.symm_apply_apply]
  have hk : LinearMap.ker f = M := by
    ext z
    rw [LinearMap.mem_ker]
    change (B.mkQ (e.symm z).1, C.mkQ (e.symm z).2) = ((0 : O ⧸ B), (0 : O ⧸ C)) ↔ _
    rw [Prod.mk.injEq, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hz
      exact ⟨e.symm z, hz, e.apply_symm_apply z⟩
    · rintro ⟨x, hx, rfl⟩
      change (e.symm (e x)).1 ∈ B ∧ (e.symm (e x)).2 ∈ C
      rw [e.symm_apply_apply]
      exact hx
  have inclusion : M.toAddSubgroup ≤ P.toAddSubgroup := h
  rw [Nat.mul_comm]
  change M.toAddSubgroup.relIndex P.toAddSubgroup * P.toAddSubgroup.index = _
  rw [AddSubgroup.relIndex_mul_index inclusion]
  change Nat.card ((O × O) ⧸ M) = _
  rw [← hk, Nat.card_congr (f.quotKerEquivOfSurjective sur).toEquiv, Nat.card_prod]

theorem pair_power (h : (B.prod C).map e.toLinearMap ≤ P)
    {p b c t : ℕ} (hp : Nat.Prime p)
    (hb : Nat.card (O ⧸ B) = p ^ b) (hc : Nat.card (O ⧸ C) = p ^ c)
    (ht : Nat.card ((O × O) ⧸ P) = p ^ t) :
    t ≤ b + c ∧
      ((B.prod C).map e.toLinearMap).toAddSubgroup.relIndex P.toAddSubgroup =
        p ^ (b + c - t) := by
  have eq := pair_index B C e P h
  rw [hb, hc, ht, ← pow_add] at eq
  have bound : p ^ t ≤ p ^ (b + c) :=
    Nat.le_of_dvd (pow_pos hp.pos _) ⟨_, eq.symm⟩
  have le : t ≤ b + c := (pow_le_pow_iff_right₀ hp.one_lt).mp bound
  refine ⟨le, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos t) ?_⟩
  rw [eq, ← pow_add, Nat.add_sub_of_le le]

end Q473.PairIndex839
#print axioms Q473.PairIndex839.pair_index
#print axioms Q473.PairIndex839.pair_power
