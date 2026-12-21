import Q473StrataChevalleyN

namespace Q473Plus.Effect.FiniteProof
open Payload.GeometricFamily.Ranked

theorem componentParentOpen68 {X B I : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [Finite I] (p : X → B) (hp : Continuous p) (η : B)
    (generic : ∀ U : Set B, IsOpen U → U.Nonempty → η ∈ U)
    (parent : Set B) (op : IsOpen parent) (mem : η ∈ parent)
    (V : I → Set X) (opened : ∀ i, IsOpen (V i))
    (sep : ∀ i j, i ≠ j → ∀ x, p x = η → x ∈ V i → x ∉ V j)
    (pieces : ∀ i j, i ≠ j → ∃ s : Finset (Set B × Set B),
      (∀ t ∈ s, IsOpen t.1 ∧ IsClosed t.2) ∧
      p '' (V i ∩ V j) = ⋃ t ∈ s, t.1 ∩ t.2) :
    ∃ W : Set B, IsOpen W ∧ η ∈ W ∧ W ⊆ parent ∧
      (∀ i, IsOpen (V i ∩ p ⁻¹' W)) ∧
      (∀ i j, i ≠ j → Disjoint W (closure (p '' (V i ∩ V j)))) ∧
      (∀ i j, i ≠ j → Disjoint (V i ∩ p ⁻¹' W) (V j ∩ p ⁻¹' W)) ∧
      (∀ i x, p x = η → (x ∈ V i ∩ p ⁻¹' W ↔ x ∈ V i)) := by
  classical
  let bad (t : {t : I × I // t.1 ≠ t.2}) :=
    closure (p '' (V t.val.1 ∩ V t.val.2))
  let W := parent ∩ (⋃ t, bad t)ᶜ
  have ow : IsOpen W := op.inter (isClosed_iUnion_of_finite
    (fun t => show IsClosed (bad t) from isClosed_closure)).isOpen_compl
  have hw : η ∈ W := by
    refine ⟨mem, ?_⟩
    intro h
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp h
    refine avoidFiniteLocallyClosed η generic _ ?_ (pieces _ _ t.property) ht
    rintro ⟨x,⟨hi,hj⟩,hx⟩
    exact sep _ _ t.property x hx hi hj
  have avoid (i j : I) (h : i ≠ j) : Disjoint W (closure (p '' (V i ∩ V j))) :=
    Set.disjoint_left.mpr fun _ hx hy =>
      hx.2 (Set.mem_iUnion.mpr ⟨⟨(i,j),h⟩,hy⟩)
  refine ⟨W,ow,hw,Set.inter_subset_left,fun i => (opened i).inter (ow.preimage hp),
    avoid,?_,?_⟩
  · intro i j h
    exact Set.disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp (avoid i j h) hx.2 (subset_closure ⟨x,⟨hx.1,hy.1⟩,rfl⟩)
  · intro i x hx
    exact ⟨fun h => h.1, fun h => ⟨h,show p x ∈ W from hx.symm ▸ hw⟩⟩

end Q473Plus.Effect.FiniteProof
