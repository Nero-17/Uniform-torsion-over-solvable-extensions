import Q473HilbertBranchStructureBridge
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q473Plus.Effect.Payload
theorem hilbert_branch_structure_integral473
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
                 ∃ n : ℕ, Algebra.trdeg k Y.functionField = n ∧
                   topologicalKrullDim (closure ({genericPoint Y} : Set Y)) = n)
    (models : ∀ W : irreducibleComponents X, ∀ w : X, IsGenericPoint w W.val →
      g w = genericPoint Y → ∃ (B : Scheme.{0}) (_ : IsIntegral B)
        (i : B ⟶ X), i (genericPoint B) = w ∧
        (letI := hilbertStructureAlgebra473 (i ≫ q)
         ∃ m : ℕ, Algebra.trdeg k B.functionField = m ∧ topologicalKrullDim W.val = m))
    (dropDim : ∀ y : Y, y ≠ genericPoint Y →
      topologicalKrullDim (closure ({y} : Set Y)) <
        topologicalKrullDim (closure ({genericPoint Y} : Set Y))) :
    IsIntegral X := by
  letI := hilbertStructureAlgebra473 p
  have dims := hilbert_branch_dimensions_of_stalk473 (k := k) g bij pureDim generic
    targetDim (by
      intro W w hw hit
      obtain ⟨B, hB, i, hi, dimB⟩ := models W w hw hit
      letI : IsIntegral B := hB
      have base : (i ≫ g) ≫ p = i ≫ q := by rw [Category.assoc, baseEq]
      exact ⟨B, hB, i, hi, hilbertStructureAlgebra473 (i ≫ q),
        hilbertBranchStalkMap_scalar473 (i ≫ g) p (i ≫ q) base ((congrArg g hi).trans hit),
        dimB⟩) dropDim
  apply hilbert_integral_of_generic_images g bij
  intro Z
  obtain ⟨z, hz⟩ := generic Z
  exact ⟨z, hz, (dims Z z hz).1⟩
end Q473Plus.Effect.Payload
