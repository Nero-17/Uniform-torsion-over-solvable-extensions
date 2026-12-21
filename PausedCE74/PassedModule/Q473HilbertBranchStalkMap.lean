import Q473HilbertBranchFieldDimensions
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q473Plus.Effect.Payload

noncomputable def hilbertPointStalkMap473 {B Y : Scheme.{0}} (f : B ⟶ Y)
    (x : B) (y : Y) (h : f x = y) :
    Y.presheaf.stalk y ⟶ B.presheaf.stalk x := by
  subst y
  exact f.stalkMap x

noncomputable def hilbertBranchStalkMap473 {B Y : Scheme.{0}} [IsIntegral B] [IsIntegral Y]
    (f : B ⟶ Y) (h : f (genericPoint B) = genericPoint Y) :
    Y.functionField →+* B.functionField :=
  (hilbertPointStalkMap473 f (genericPoint B) (genericPoint Y) h).hom

theorem hilbert_branch_dimensions_of_stalk473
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
    ∀ Z : irreducibleComponents X, ∀ z : X, IsGenericPoint z Z.val →
      g z = genericPoint Y ∧ topologicalKrullDim Z.val =
        topologicalKrullDim (closure ({g z} : Set Y)) := by
  refine hilbert_branch_dimensions_of_field473 (k := k) g bij pureDim generic targetDim ?_ dropDim
  intro W w hgen hit
  obtain ⟨B, hB, i, hw, alg, compatible, dimB⟩ := fields W w hgen hit
  letI : IsIntegral B := hB
  letI : Algebra k B.functionField := alg
  let emb : Y.functionField →ₐ[k] B.functionField :=
    { toRingHom := hilbertBranchStalkMap473 (i ≫ g) ((congrArg g hw).trans hit)
      commutes' := compatible }
  exact ⟨B, hB, alg, ⟨emb⟩, dimB⟩
end Q473Plus.Effect.Payload
