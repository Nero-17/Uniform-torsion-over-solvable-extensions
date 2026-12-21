import Q473HilbertTrdegWitness
import Q473Plus.Effect.ClosedSupport
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Atlas TopologicalSpace Scheme.IdealSheafData Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

theorem hilbertBranchTrdegWitness473 {K : Type} [Field K] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p] {d : ℕ}
    (S : Closeds X) (hS : (S : Set X) ∈ irreducibleComponents X)
    (lower : ∀ [IsIntegral (vanishingIdeal S).subscheme],
      letI := baseField ((vanishingIdeal S).subschemeι ≫ p)
      (d : Cardinal) ≤ Algebra.trdeg K (vanishingIdeal S).subscheme.functionField) :
    ∃ (W : Scheme.{0}) (j : W ⟶ (vanishingIdeal S).subscheme), IsOpenImmersion j ∧
      Nonempty W ∧ ∃ R : CommRingCat.{0}, Nonempty (W ≅ Spec R) ∧
        (d : WithBot ℕ∞) ≤ ringKrullDim R := by
  let j := (vanishingIdeal S).subschemeι
  have image : Set.range j = (S : Set X) := by
    unfold j
    rw [range_subschemeι, coe_support_vanishingIdeal]
  have irr : IsIrreducible (Set.range j) := by
    rw [image]
    exact hS.1
  haveI : IrreducibleSpace (vanishingIdeal S).subscheme :=
    j.isEmbedding.toHomeomorph.irreducibleSpace_iff.mpr
      (isIrreducible_iff_irreducibleSpace.mp irr)
  haveI := vanishingSubscheme_reduced S
  haveI : IsIntegral (vanishingIdeal S).subscheme :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  obtain ⟨U, au, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint (vanishingIdeal S).subscheme ∈
      (⊤ : (vanishingIdeal S).subscheme.Opens) from trivial)
  letI : Nonempty U := ⟨⟨_, hx⟩⟩
  exact hilbertTrdegWitness473 ((vanishingIdeal S).subschemeι ≫ p) U au lower

#print axioms hilbertBranchTrdegWitness473
end Q473Plus.Effect.Payload
