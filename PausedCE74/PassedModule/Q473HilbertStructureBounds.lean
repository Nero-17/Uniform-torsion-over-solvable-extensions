import Q473HilbertBranchBounds
import Q473HilbertStructureScalar
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q473Plus.Effect.Payload
theorem hilbert_branch_structure_bounds473
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (g : X ⟶ Y) (bij : Function.Bijective g)
    (pureDim : ∀ Z W : irreducibleComponents X,
      topologicalKrullDim Z.val = topologicalKrullDim W.val)
    (generic : ∀ Z : irreducibleComponents X, ∃ z : X, IsGenericPoint z Z.val)
    [LocallyOfFiniteType g]
    [∀ Z : irreducibleComponents X, QuasiSober Z.val]
    [∀ y : Y, QuasiSober (closure ({y} : Set Y))]
    {k : Type} [Field k] (p : Y ⟶ Spec (.of k)) (q : X ⟶ Spec (.of k))
    (baseEq : g ≫ p = q)
    (targetDim : letI := hilbertStructureAlgebra473 p
                 ∃ n : ℕ, (n : Cardinal) ≤ Algebra.trdeg k Y.functionField ∧
                   topologicalKrullDim (closure ({genericPoint Y} : Set Y)) = n)
    (models : ∀ W : irreducibleComponents X, ∀ w : X, IsGenericPoint w W.val →
      g w = genericPoint Y → ∃ (B : Scheme.{0}) (_ : IsIntegral B)
        (i : B ⟶ X), i (genericPoint B) = w ∧
        (letI := hilbertStructureAlgebra473 (i ≫ q)
         ∃ m : ℕ, Algebra.trdeg k B.functionField ≤ m ∧ topologicalKrullDim W.val = m))
    (dropDim : ∀ y : Y, y ≠ genericPoint Y →
      topologicalKrullDim (closure ({y} : Set Y)) <
        topologicalKrullDim (closure ({genericPoint Y} : Set Y))) :
    ∀ Z : irreducibleComponents X, ∀ z : X, IsGenericPoint z Z.val →
      g z = genericPoint Y ∧ topologicalKrullDim Z.val =
        topologicalKrullDim (closure ({g z} : Set Y)) := by
  letI := hilbertStructureAlgebra473 p
  refine hilbert_branch_dimensions_bounds473 (k := k) g bij pureDim generic targetDim ?_ dropDim
  intro W w hw hit
  obtain ⟨B, hB, i, hi, dimB⟩ := models W w hw hit
  letI : IsIntegral B := hB
  letI := hilbertStructureAlgebra473 (i ≫ q)
  have base : (i ≫ g) ≫ p = i ≫ q := by rw [Category.assoc, baseEq]
  have image : (i ≫ g) (genericPoint B) = genericPoint Y := (congrArg g hi).trans hit
  exact ⟨B, hB, hilbertStructureAlgebra473 (i ≫ q),
    ⟨hilbertStructureEmbedding473 (i ≫ g) p (i ≫ q) base image⟩, dimB⟩
end Q473Plus.Effect.Payload
