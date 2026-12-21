import Q473HilbertBranchStalkMap
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q473Plus.Effect.Payload
theorem hilbert_branch_stalk_integral473
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (g : X ⟶ Y) (bij : Function.Bijective g)
    (pureDim : ∀ Z W : irreducibleComponents X,
      topologicalKrullDim Z.val = topologicalKrullDim W.val)
    (generic : ∀ Z : irreducibleComponents X, ∃ z : X, IsGenericPoint z Z.val)
    [LocallyOfFiniteType g]
    [∀ Z : irreducibleComponents X, QuasiSober Z.val]
    [∀ y : Y, QuasiSober (closure ({y} : Set Y))]
    {k : Type} [Field k] [Algebra k Y.functionField]
    (targetDim : ∃ n : ℕ, Algebra.trdeg k Y.functionField = n ∧
      topologicalKrullDim (closure ({genericPoint Y} : Set Y)) = n)
    (fields : ∀ W : irreducibleComponents X, ∀ w : X, IsGenericPoint w W.val →
      ∀ hit : g w = genericPoint Y, ∃ (B : Scheme.{0}) (_ : IsIntegral B),
        ∃ (i : B ⟶ X) (hw : i (genericPoint B) = w) (_ : Algebra k B.functionField),
        (∀ a : k, hilbertBranchStalkMap473 (i ≫ g) ((congrArg g hw).trans hit)
          (algebraMap k Y.functionField a) = algebraMap k B.functionField a) ∧
        ∃ m : ℕ, Algebra.trdeg k B.functionField = m ∧ topologicalKrullDim W.val = m)
    (dropDim : ∀ y : Y, y ≠ genericPoint Y →
      topologicalKrullDim (closure ({y} : Set Y)) <
        topologicalKrullDim (closure ({genericPoint Y} : Set Y))) :
    IsIntegral X ∧ ∀ Z : irreducibleComponents X, ∀ z : X, IsGenericPoint z Z.val →
      ∀ W : irreducibleComponents X, ∀ w : X, IsGenericPoint w W.val → z = w := by
  have dominant := hilbert_branch_dimensions_of_stalk473 (k := k) g bij pureDim generic
    targetDim fields dropDim
  constructor
  · apply hilbert_integral_of_generic_images g bij
    intro Z
    obtain ⟨z, hz⟩ := generic Z
    exact ⟨z, hz, (dominant Z z hz).1⟩
  · intro Z z hz W w hw
    exact bij.1 ((dominant Z z hz).1.trans (dominant W w hw).1.symm)
end Q473Plus.Effect.Payload
