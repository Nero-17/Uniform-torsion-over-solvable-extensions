import Q473HilbertJointStructureCount
import Q473Plus.Effect.ClosedSupport
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory AlgebraicGeometry Scheme.IdealSheafData Topology
set_option backward.isDefEq.respectTransparency false

theorem hilbert_joint_canonical_model473 {K : Type} [Field K] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of K)) (branchDim : ℕ)
    (formula : ∀ (S : Closeds X), (S : Set X) ∈ irreducibleComponents X →
      ∀ [IsIntegral (vanishingIdeal S).subscheme],
        letI := hilbertStructureAlgebra473 ((vanishingIdeal S).subschemeι ≫ p)
        Algebra.trdeg K (vanishingIdeal S).subscheme.functionField = branchDim)
    (W : irreducibleComponents X) :
    ∃ (B : Scheme.{0}) (_ : IsIntegral B) (i : B ⟶ X),
      i (genericPoint B) = (genericPoints.ofComponent W).val ∧
        (letI := hilbertStructureAlgebra473 (i ≫ p)
         Algebra.trdeg K B.functionField = branchDim) := by
  let S : Closeds X := ⟨W.val, isClosed_of_mem_irreducibleComponents W.val W.property⟩
  let j := (vanishingIdeal S).subschemeι
  have image : Set.range j = W.val := by
    unfold j
    rw [range_subschemeι, coe_support_vanishingIdeal] <;> rfl
  have irr : IsIrreducible (Set.range j) := by
    rw [image]
    exact W.property.1
  haveI : IrreducibleSpace (vanishingIdeal S).subscheme :=
    j.isEmbedding.toHomeomorph.irreducibleSpace_iff.mpr
      (isIrreducible_iff_irreducibleSpace.mp irr)
  haveI := vanishingSubscheme_reduced S
  haveI : IsIntegral (vanishingIdeal S).subscheme :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  have mem : (genericPoints.ofComponent W).val ∈ Set.range j := by
    rw [image]
    exact (genericPoints.isGenericPoint_ofComponent W).mem
  obtain ⟨x,hx⟩ := mem
  have hi : j (genericPoint (vanishingIdeal S).subscheme) = (genericPoints.ofComponent W).val := by
    have hs := (genericPoint_specializes x).map j.continuous
    rw [hx] at hs
    refine (hs.antisymm ?_).eq
    apply (genericPoints.isGenericPoint_ofComponent W).specializes
    rw [← image]
    exact Set.mem_range_self _
  exact ⟨(vanishingIdeal S).subscheme, inferInstance, j, hi, formula S W.property⟩
end Q473Plus.Effect.Payload
