import Mathlib

namespace Q473Plus.Effect.Payload.HilbertBoundedCode

theorem greedy_span {L V : Type} [Field L] [AddCommGroup V] [Module L V]
    {d : ℕ} (v : Fin d → V) (s : Finset (Fin d))
    (h : ∀ i, v i ∉ Submodule.span L (v '' Set.Iio i) → i ∈ s) (i : Fin d) :
    v i ∈ Submodule.span L (Set.range (fun j : ↥s => v j.val)) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : v i ∈ Submodule.span L (v '' Set.Iio i)
    · refine (Submodule.span_le.mpr ?_ : Submodule.span L (v '' Set.Iio i) ≤
        Submodule.span L (Set.range (fun j : ↥s => v j.val))) hi
      rintro _ ⟨j, hj, rfl⟩
      exact ih j hj
    · exact Submodule.subset_span ⟨⟨i, h i hi⟩, rfl⟩

end Q473Plus.Effect.Payload.HilbertBoundedCode
