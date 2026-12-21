import ComponentOpen65

namespace Q473Plus.Effect.FiniteProof

theorem separateComponentLoci68 {X I : Type*} [TopologicalSpace X] [Finite I]
    (C : I → Set X) (η : I → X)
    (generic : ∀ i, closure ({η i} : Set X) = C i)
    (distinct : ∀ i j, i ≠ j → ¬ C i ⊆ C j)
    (cover : ∀ x, ∃ i, x ∈ C i)
    (locus : ∀ i, Set ↥(C i)) (op : ∀ i, IsOpen (locus i))
    (hit : ∀ i, (locus i).Nonempty) :
    ∃ U : I → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, η i ∈ U i) ∧
      (∀ i, U i ⊆ C i) ∧ (∀ i, Subtype.val ⁻¹' U i ⊆ locus i) ∧
      (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
      IsClosed (⋃ i, U i)ᶜ ∧ ∀ i, η i ∉ (⋃ j, U j)ᶜ := by
  classical
  obtain ⟨W,ow,_,live,inside⟩ := liftComponentOpen65 C η generic distinct cover locus op hit
  have closed (i : I) : IsClosed (C i) := by
    rw [← generic i]
    exact isClosed_closure
  let U (i : I) := W ∩ (⋃ j : {j : I // i ≠ j}, C j.val)ᶜ
  have opened (i : I) : IsOpen (U i) :=
    ow.inter (isClosed_iUnion_of_finite (fun j : {j : I // i ≠ j} => closed j.val)).isOpen_compl
  have mem (i : I) : η i ∈ U i := by
    refine ⟨not_not.mp (live i), ?_⟩
    intro h
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
    apply distinct i j.val j.property
    rw [← generic i]
    exact closure_minimal (Set.singleton_subset_iff.mpr hj) (closed j.val)
  have sub (i : I) : U i ⊆ C i := by
    intro x hx
    obtain ⟨j,hj⟩ := cover x
    by_cases h : i = j
    · exact h.symm ▸ hj
    · exact False.elim (hx.2 (Set.mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩))
  refine ⟨U,opened,mem,sub,?_,?_,(isOpen_iUnion opened).isClosed_compl,?_⟩
  · intro i x hx
    exact inside i (show x.val ∈ W from hx.1)
  · intro i j h
    exact Set.disjoint_left.mpr fun _ hx hy =>
      hx.2 (Set.mem_iUnion.mpr ⟨⟨j,h⟩,sub j hy⟩)
  · exact fun i hn => hn (Set.mem_iUnion.mpr ⟨i,mem i⟩)

end Q473Plus.Effect.FiniteProof
