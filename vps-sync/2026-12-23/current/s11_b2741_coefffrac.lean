import Mathlib

namespace Q473.CoeffFrac2741

variable (k : Type*) {L : Type*} [Field k] [Field L] [Algebra k L]

theorem coeff_fraction {n : ℕ} (c : Fin n → L) :
    (Algebra.adjoin k (Set.range c)).FG ∧
    ∀ x : L, x ∈ IntermediateField.adjoin k (Set.range c) ↔
      ∃ a ∈ Algebra.adjoin k (Set.range c), ∃ b ∈ Algebra.adjoin k (Set.range c),
        b ≠ 0 ∧ x = a / b := by
  classical
  constructor
  · refine ⟨(Set.finite_range c).toFinset, ?_⟩
    simp
  let A := Algebra.adjoin k (Set.range c)
  let K := IntermediateField.adjoin k (Set.range c)
  let P : L → Prop := fun x => ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b
  have base : ∀ {x : L}, x ∈ A → P x := by
    intro x hx
    exact ⟨x, hx, 1, A.one_mem, one_ne_zero, (div_one x).symm⟩
  let F : IntermediateField k L :=
    { carrier := {x | P x}
      zero_mem' := base A.zero_mem
      one_mem' := base A.one_mem
      algebraMap_mem' := fun r => base (A.algebraMap_mem r)
      add_mem' := by
        rintro _ _ ⟨a, ha, b, hb, h, rfl⟩ ⟨u, hu, v, hv, g, rfl⟩
        exact ⟨a*v + u*b, A.add_mem (A.mul_mem ha hv) (A.mul_mem hu hb),
          b*v, A.mul_mem hb hv, mul_ne_zero h g, by field_simp <;> ring⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, h, rfl⟩ ⟨u, hu, v, hv, g, rfl⟩
        exact ⟨a*u, A.mul_mem ha hu, b*v, A.mul_mem hb hv, mul_ne_zero h g,
          div_mul_div_comm _ _ _ _⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, h, rfl⟩
        by_cases e : a = 0
        · subst a
          simpa using (base A.zero_mem : P 0)
        · exact ⟨b, hb, a, ha, e, inv_div _ _⟩ }
  have lower : K ≤ F := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    exact base (Algebra.subset_adjoin hx)
  have upper : A ≤ K.toSubalgebra := by
    apply Algebra.adjoin_le
    intro x hx
    exact IntermediateField.subset_adjoin k _ hx
  intro x
  constructor
  · exact fun hx => lower hx
  · rintro ⟨a, ha, b, hb, _, rfl⟩
    exact K.div_mem (upper ha) (upper hb)

end Q473.CoeffFrac2741
