import Q473Plus.Effect.ChartTuple

namespace Q473Plus.Effect.Payload

variable {k S J Ω : Type} [Field k] [Field S] [Algebra k S] [Field Ω]
    (A : J → Subalgebra k S) (h t : J → Sˣ) (ι : S →+* Ω)

theorem tupleSpace_iff_mapped_matching (d : ℤ × ℤ) (s : S × (∀ j, A j)) :
    s ∈ tupleSpace A h t d ↔
      ∀ j, ι (s.2 j : S) = ι s.1 * ι (chartFactor h t d j) := by
  constructor
  · rintro ⟨u, rfl⟩ j
    exact map_mul ι u.val (chartFactor h t d j)
  · intro eq
    have localEq (j : J) : s.1 * chartFactor h t d j = (s.2 j : S) := by
      apply ι.injective
      rw [map_mul]
      exact (eq j).symm
    have valid : s.1 ∈ chartSpace A h t d := by
      intro j
      rw [localEq j]
      exact (s.2 j).property
    refine ⟨⟨s.1, valid⟩, ?_⟩
    apply Prod.ext
    · rfl
    funext j
    exact Subtype.ext (localEq j)

theorem negativeTuple_of_mapped_matching (e : ℕ) (s : S × (∀ j, A j))
    (matching : ∀ j, ι (s.2 j : S) = ι s.1 * ι (chartFactor h t (-1,e) j))
    (nonzero : ι s.1 ≠ 0) :
    s ∈ tupleSpace A h t (-1,e) ∧ s ≠ 0 := by
  refine ⟨(tupleSpace_iff_mapped_matching A h t ι _ s).2 matching, ?_⟩
  intro hz
  apply nonzero
  rw [hz]
  exact map_zero ι

#print axioms tupleSpace_iff_mapped_matching
#print axioms negativeTuple_of_mapped_matching
end Q473Plus.Effect.Payload
