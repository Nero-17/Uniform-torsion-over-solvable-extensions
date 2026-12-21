import Q473HilbertAffineStalkTransfer
open TopologicalSpace Topology AlgebraicGeometry CategoryTheory
namespace Q473Plus.Effect.Payload

theorem hilbert_chart_dimension473 {B : Scheme.{0}} [IsIntegral B]
    (K : Type) [Field K] [Algebra K B.functionField]
    (charts : ∀ x : B, ∃ (A : Scheme.{0}) (_ : IsIntegral A) (_ : IsAffine A)
      (i : A ⟶ B) (_ : IsOpenImmersion i) (hit : i (genericPoint A) = genericPoint B)
      (m : ℕ), x ∈ Set.range i ∧ topologicalKrullDim A = m ∧
        letI := ((branchGenericMap i hit).comp (algebraMap K B.functionField)).toAlgebra
        Algebra.trdeg K A.functionField = m) :
    ∃ m : ℕ, topologicalKrullDim B = m ∧ Algebra.trdeg K B.functionField = m := by
  obtain ⟨A,hA,_,i,hi,hit,m,_,dim,localDim⟩ := charts (genericPoint B)
  letI : IsIntegral A := hA
  letI : IsOpenImmersion i := hi
  have ht := hilbert_open_branch_trdeg473 i hit K m localDim
  refine ⟨m,le_antisymm ?_ (dim.ge.trans i.isEmbedding.isInducing.topologicalKrullDim_le),ht⟩
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun Z => ?_
  obtain ⟨x,hx⟩ := Z.isIrreducible.nonempty
  obtain ⟨T,hT,_,j,hj,gen,n,⟨y,rfl⟩,dt,lt⟩ := charts x
  letI : IsIntegral T := hT
  letI : IsOpenImmersion j := hj
  have eq : n = m := by
    have h := (hilbert_open_branch_trdeg473 j gen K n lt).symm.trans ht
    exact_mod_cast h
  have hemb := j.isOpenEmbedding
  let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding j hemb
  let W := e.symm ⟨Z,⟨y,hx⟩⟩
  have he : IrreducibleCloseds.map j hemb.continuous W = Z :=
    congrArg Subtype.val (e.apply_symm_apply ⟨Z,⟨y,hx⟩⟩)
  rw [← he, hemb.coheight_map]
  exact (Order.coheight_le_krullDim W).trans (dt.trans (congrArg Nat.cast eq)).le

end Q473Plus.Effect.Payload
