import Q473StrataOpenTransfer86
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open TopologicalSpace
theorem genericAvoidsClosedNative09 {X ι : Type} [TopologicalSpace X] [Finite ι]
    {z : X} {Z : Set X} (h : IsGenericPoint z Z)
    (C : ι → Set X) (hc : ∀ i, IsClosed (C i))
    (hn : ∀ i, ¬ Z ⊆ C i) :
    (∀ i, z ∉ C i) ∧
    ∃ U : Set Z, IsOpen U ∧ U.Nonempty ∧
      ∀ x : Z, x ∈ U ↔ ∀ i, (x : X) ∉ C i := by
  have he : closure ({z} : Set X) = Z := h
  have hz : z ∈ Z := by
    rw [← he]
    exact subset_closure rfl
  have ha : ∀ i, z ∉ C i := by
    intro i hi
    apply hn i
    rw [← he]
    exact closure_minimal (Set.singleton_subset_iff.mpr hi) (hc i)
  refine ⟨ha, ⋂ i, (Subtype.val : Z → X) ⁻¹' (C i)ᶜ, ?_, ?_, ?_⟩
  · exact isOpen_iInter_of_finite fun i =>
      (hc i).isOpen_compl.preimage continuous_subtype_val
  · exact ⟨⟨z,hz⟩,Set.mem_iInter.mpr fun i => ha i⟩
  · intro x
    simp
end Q473Plus.Effect.FiniteProof.Strat23Support
