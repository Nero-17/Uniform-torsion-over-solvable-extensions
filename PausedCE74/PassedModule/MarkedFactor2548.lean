import Mathlib
namespace Q473.Kummer473
theorem markedFactor2548 {R : Type*} [CommRing R] (I : Ideal R) (E : R) :
    Ideal.comap (Ideal.Quotient.mk I)
      (Ideal.span {1 - Ideal.Quotient.mk I E}) = I ⊔ Ideal.span {1 - E} := by
  apply le_antisymm
  · intro x hx
    change Ideal.Quotient.mk I x ∈ Ideal.span {1 - Ideal.Quotient.mk I E} at hx
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hdiff : x - (1 - E) * a ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, map_mul, map_sub, map_one, hb, sub_self]
    exact Submodule.mem_sup.mpr ⟨_, hdiff, (1 - E) * a,
      Ideal.mem_span_singleton.mpr ⟨a, rfl⟩, sub_add_cancel _ _⟩
  · apply sup_le
    · intro x hx
      change Ideal.Quotient.mk I x ∈ Ideal.span {1 - Ideal.Quotient.mk I E}
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact Ideal.zero_mem _
    · apply Ideal.span_le.mpr
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      change Ideal.Quotient.mk I (1 - E) ∈ Ideal.span {1 - Ideal.Quotient.mk I E}
      rw [map_sub, map_one]
      exact Ideal.subset_span (Set.mem_singleton _)
end Q473.Kummer473
