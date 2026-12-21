import AtlasPowerBase

namespace Q473Plus.Effect.FiniteProof

theorem liftComponentOpen65 {X I : Type*} [TopologicalSpace X] [Finite I]
    (C : I → Set X) (η : I → X)
    (generic : ∀ i, closure ({η i} : Set X) = C i)
    (distinct : ∀ i j, i ≠ j → ¬ C i ⊆ C j)
    (cover : ∀ x, ∃ i, x ∈ C i)
    (V : ∀ i, Set ↥(C i)) (op : ∀ i, IsOpen (V i))
    (hit : ∀ i, (V i).Nonempty) :
    ∃ W : Set X, IsOpen W ∧ IsClosed Wᶜ ∧
      (∀ i, η i ∉ Wᶜ) ∧ ∀ i, Subtype.val ⁻¹' W ⊆ V i := by
  classical
  have lift (i : I) : ∃ U : Set X, IsOpen U ∧ Subtype.val ⁻¹' U = V i :=
    isOpen_induced_iff.mp (op i)
  choose U opened eq using lift
  have closed (i : I) : IsClosed (C i) := by
    rw [← generic i]
    exact isClosed_closure
  let piece (i : I) := U i ∩ (⋃ j : {j : I // i ≠ j}, C j.val)ᶜ
  have opPiece (i : I) : IsOpen (piece i) :=
    (opened i).inter (isClosed_iUnion_of_finite (fun j : {j : I // i ≠ j} =>
      closed j.val)).isOpen_compl
  have ow := isOpen_iUnion opPiece
  refine ⟨⋃ i, piece i, ow, ow.isClosed_compl, ?_, ?_⟩
  · intro i out
    apply out
    refine Set.mem_iUnion.mpr ⟨i, ?_, ?_⟩
    · by_contra h
      have inc : C i ⊆ (U i)ᶜ := by
        rw [← generic i]
        exact closure_minimal (Set.singleton_subset_iff.mpr h) (opened i).isClosed_compl
      obtain ⟨x,hx⟩ := hit i
      rw [← eq i] at hx
      exact inc x.property hx
    · intro mem
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp mem
      apply distinct i j.val j.property
      rw [← generic i]
      exact closure_minimal (Set.singleton_subset_iff.mpr hj) (closed j.val)
  · intro i x hx
    obtain ⟨j,hj,hrest⟩ := Set.mem_iUnion.mp hx
    have same : j = i := by
      by_contra h
      exact hrest (Set.mem_iUnion.mpr ⟨⟨i,h⟩, x.property⟩)
    subst j
    rw [← eq i]
    exact hj

end Q473Plus.Effect.FiniteProof
