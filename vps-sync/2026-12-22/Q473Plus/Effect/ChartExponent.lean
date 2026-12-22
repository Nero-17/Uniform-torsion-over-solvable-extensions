import Mathlib

namespace Q473Plus.Effect.Atlas.Query

abbrev chartExp (r d : ℕ) :=
  {v : Fin 1 × Fin r → Fin (d+1) // ∑ i, (v i).val = d}

theorem chartExp_degree {r : ℕ} (v : Fin 1 × Fin r →₀ ℕ) :
    v.degree = ∑ i, v i := by
  change v.sum (fun _ n => n) = _
  rw [Finsupp.sum_fintype _ _ (by simp)]

noncomputable def chartExpMap (r d : ℕ) :
    chartExp r d ≃ {v : Fin 1 × Fin r →₀ ℕ // v.degree = d} where
  toFun v := ⟨Finsupp.equivFunOnFinite.symm (fun i => (v.val i).val), by
    rw [chartExp_degree]
    exact v.property⟩
  invFun v := ⟨fun i => ⟨v.val i, Nat.lt_succ_of_le (by
    have h : ∑ j, v.val j = d := (chartExp_degree v.val).symm.trans v.property
    exact (Finset.single_le_sum (f := fun j => v.val j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans_eq h)⟩,
    (chartExp_degree v.val).symm.trans v.property⟩
  left_inv v := Subtype.ext (funext fun i => Fin.ext rfl)
  right_inv v := Subtype.ext (Finsupp.ext fun i => rfl)

end Q473Plus.Effect.Atlas.Query

