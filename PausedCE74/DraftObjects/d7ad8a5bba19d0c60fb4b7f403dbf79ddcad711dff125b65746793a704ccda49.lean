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
  · dsimp [J]
    rw [mul_sup, Ideal.span_singleton_mul_span_singleton]
    refine sup_le (Ideal.mul_le.mpr (fun a _ b hb => I.mul_mem_left a hb)) ?_
    apply Ideal.span_le.mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact he
end Q473.Kummer473
