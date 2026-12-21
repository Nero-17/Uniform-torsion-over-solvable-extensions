import Q473StrataReviewAC
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
set_option backward.isDefEq.respectTransparency false

theorem baseFunctionFieldCharZero94 {k : Type} [Field k] [CharZero k]
    {B : Scheme.{0}} [IsIntegral B] (t : B ⟶ Spec (CommRingCat.of k)) :
    CharZero B.functionField := by
  let f : k →+* B.functionField :=
    (StructureSheaf.toStalk k (t (genericPoint B)) ≫ t.stalkMap (genericPoint B)).hom
  constructor
  intro m n h
  apply Nat.cast_injective (R := k)
  apply f.injective
  simpa only [map_natCast] using h

theorem shrinkCharZeroAtlas94 {k : Type} [Field k] [CharZero k] (a : Ranked k) (ha : AtlasLocal a)
    [IsIntegral a.family.B]
    [IsReduced (pullback a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B)))]
    (parent : a.family.B.Opens) (mem : genericPoint a.family.B ∈ parent) (d : ℕ) :
    ∃ (V : {C : ↥(irreducibleComponents ↥(pullback a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B)))) //
      ¬ topologicalKrullDim ↥C.val < d.pred} → a.family.X.Opens) (W : a.family.B.Opens),
      genericPoint a.family.B ∈ W ∧ W ≤ parent ∧ (∀ i, Smooth ((V i).ι ≫ a.family.π)) ∧
      (∀ i, pullback.fst a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B)) i.val.property.1.genericPoint ∈
        ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B))) ∧
      (∀ i, (pullback.fst a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))) ⁻¹'
        ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B)) ⊆ i.val.val) ∧
      ∀ i j, i ≠ j → Disjoint ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B))
        ((V j : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B)) := by
  letI : CharZero a.family.B.functionField := baseFunctionFieldCharZero94 (k := k) a.family.t
  exact shrinkReducedAtlas92 a ha parent mem d

#print axioms baseFunctionFieldCharZero94
#print axioms shrinkCharZeroAtlas94
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
