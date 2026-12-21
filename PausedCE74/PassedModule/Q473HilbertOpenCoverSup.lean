import Q473HilbertFirstFiniteDimensions
open TopologicalSpace Topology
namespace Q473Plus.Effect.Payload
theorem hilbert_open_cover_sup473 {X : Type} [TopologicalSpace X] {I : Type}
    (V : I → Set X) (op : ∀ t, IsOpen (V t)) (cover : ∀ x, ∃ t, x ∈ V t) :
    topologicalKrullDim X = ⨆ t, topologicalKrullDim (V t) := by
  refine le_antisymm ?_ (iSup_le fun t => topologicalKrullDim_subspace_le X (V t))
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun Z => ?_
  obtain ⟨x,hx⟩ := Z.isIrreducible.nonempty
  obtain ⟨t,ht⟩ := cover x
  have hemb := (op t).isOpenEmbedding_subtypeVal
  let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding (Subtype.val : V t → X) hemb
  let W := e.symm ⟨Z,⟨⟨x,ht⟩,hx⟩⟩
  have he : IrreducibleCloseds.map (Subtype.val : V t → X) hemb.continuous W = Z :=
    congrArg Subtype.val (e.apply_symm_apply ⟨Z,⟨⟨x,ht⟩,hx⟩⟩)
  rw [← he, hemb.coheight_map]
  exact (Order.coheight_le_krullDim W).trans (le_iSup (fun t => topologicalKrullDim (V t)) t)
end Q473Plus.Effect.Payload
