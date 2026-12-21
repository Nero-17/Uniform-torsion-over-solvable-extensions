import MarkedConormal2548
namespace Q473.Kummer473
theorem markedLift2548 {R : Type*} [CommRing R] (I : Ideal R) (E : R)
    (he : E * (1 - E) ∈ I) (n : ℕ) :
    let J := I ⊔ Ideal.span {1 - E}
    (∀ a ∈ J ^ n, ∃ b ∈ I ^ n, a - b ∈ J ^ (n + 1)) ∧
    (∀ a ∈ I ^ n, a ∈ J ^ (n + 1) ↔ a ∈ I ^ n * J) := by
  intro J
  apply markedConormal2548 I J E le_sup_left
  · exact (show Ideal.span {1 - E} ≤ J from le_sup_right)
      (Ideal.subset_span (Set.mem_singleton _))
  · apply Ideal.mul_le.mpr
    intro a ha b hb
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hb
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hw
    rw [mul_add]
    apply I.add_mem
    · exact I.mul_mem_left _ hv
    · rw [show E * u * ((1 - E) * z) = (u * z) * (E * (1 - E)) by ring]
      exact I.mul_mem_left _ he
end Q473.Kummer473
