import AtlasHitAffine

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

theorem sourceDen {A F ι : Type} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] [Fintype ι] (x : ι → F) :
    ∃ f : A, f ≠ 0 ∧ ∀ i, ∃ a : A, algebraMap A F a = x i * algebraMap A F f := by
  classical
  suffices ∀ s : Finset ι, ∃ f : A, f ≠ 0 ∧ ∀ i ∈ s, ∃ a : A,
      algebraMap A F a = x i * algebraMap A F f by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨f, hf, h⟩ := ih
    obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj (nonZeroDivisors A) (x j)
    refine ⟨b.val * f, mul_ne_zero (nonZeroDivisors.ne_zero b.property) hf, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨a * f, by rw [map_mul, map_mul, ← mul_assoc, e]⟩
    · obtain ⟨c, hc⟩ := h i hi
      exact ⟨c * b.val, by rw [mul_comm b.val f, map_mul, map_mul, hc, mul_assoc]⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
