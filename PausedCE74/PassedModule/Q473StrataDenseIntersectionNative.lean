import Q473StrataCommonGeneric
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open AlgebraicGeometry
theorem denseIntersectionNative03 {X ι : Type} [TopologicalSpace X]
    [Finite ι] (V : ι → Set X) (op : ∀ i, IsOpen (V i))
    (dense : ∀ i, Dense (V i))
    (U : Set X) (hu : IsOpen U) (hne : U.Nonempty) :
    IsOpen (U ∩ ⋂ i, V i) ∧ (U ∩ ⋂ i, V i).Nonempty ∧ (U ∩ ⋂ i, V i) ⊆ U := by
  classical
  letI := Fintype.ofFinite ι
  have aux : ∀ s : Finset ι, IsOpen (U ∩ ⋂ i ∈ s, V i) ∧
      (U ∩ ⋂ i ∈ s, V i).Nonempty := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using And.intro hu hne
    | @insert i s _ ih =>
      rw [show (U ∩ ⋂ j ∈ insert i s, V j) = (U ∩ ⋂ j ∈ s, V j) ∩ V i by
        ext y
        simp [and_assoc, and_left_comm, and_comm]]
      obtain ⟨x,hx⟩ := ih.2
      obtain ⟨y,hy,hi⟩ := mem_closure_iff.mp (dense i x) _ ih.1 hx
      exact ⟨ih.1.inter (op i), y, hy, hi⟩
  refine ⟨hu.inter (isOpen_iInter_of_finite op),?_,Set.inter_subset_left⟩
  simpa using (aux Finset.univ).2
end Q473Plus.Effect.FiniteProof.Strat23Support
