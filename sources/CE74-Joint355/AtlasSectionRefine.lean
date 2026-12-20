import CommonNegative
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry
theorem section_product_refinement {X : Scheme.{0}} [IsIntegral X] {J I : Type}
    (U : J → X.Opens) (V : I → X.Opens) (hu : iSup U = ⊤) (hv : iSup V = ⊤)
    (pu : ∀ i, genericPoint X ∈ U i) (pv : ∀ i, genericPoint X ∈ V i) :
    ∃ W : J × I → X.Opens, iSup W = ⊤ ∧ (∀ j, genericPoint X ∈ W j) ∧
      (∀ j, Nonempty (W j)) ∧ (∀ j, W j ≤ V j.2) ∧ ∀ j, W j ≤ U j.1 := by
  refine ⟨fun j => U j.1 ⊓ V j.2, ?_, fun j => ⟨pu _,pv _⟩,
    fun j => ⟨⟨genericPoint X,pu _,pv _⟩⟩, fun _ => inf_le_right, fun _ => inf_le_left⟩
  apply top_unique
  intro x _
  have a : x ∈ iSup U := by rw [hu]; trivial
  have b : x ∈ iSup V := by rw [hv]; trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp a
  obtain ⟨k,hk⟩ := TopologicalSpace.Opens.mem_iSup.mp b
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(i,k),hi,hk⟩
#print axioms section_product_refinement
end Q473Plus.Effect.Payload

