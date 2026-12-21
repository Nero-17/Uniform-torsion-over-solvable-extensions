import Q473HilbertAffineStalkTransfer
open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
namespace Q473Plus.Effect.Payload
theorem hilbert_open_dimension473
    {A B : Scheme.{0}} [IsIntegral A] [IsIntegral B]
    (i : A ⟶ B) [IsOpenImmersion i]
    (hit : i (genericPoint A) = genericPoint B)
    (K : Type) [Field K] [Algebra K B.functionField] (m : ℕ)
    (full : topologicalKrullDim B ≤ topologicalKrullDim A)
    (dim : topologicalKrullDim A = m)
    (localDim : letI := ((branchGenericMap i hit).comp
      (algebraMap K B.functionField)).toAlgebra
      Algebra.trdeg K A.functionField = m) :
    topologicalKrullDim B = m ∧ Algebra.trdeg K B.functionField = m := by
  have lower : topologicalKrullDim A ≤ topologicalKrullDim B :=
    i.isEmbedding.isInducing.topologicalKrullDim_le
  exact ⟨(le_antisymm full lower).trans dim,
    hilbert_open_branch_trdeg473 i hit K m localDim⟩
end Q473Plus.Effect.Payload
