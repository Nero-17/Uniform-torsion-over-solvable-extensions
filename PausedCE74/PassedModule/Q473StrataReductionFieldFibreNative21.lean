import Q473StrataSameBaseReductionNative15
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry Topology Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false

theorem reductionFieldFibreNative21 {K L : Type} [Field K] [Field L]
    (a : Ranked K) (b : Spec (CommRingCat.of L) ⟶ a.family.B) :
    let S : TopologicalSpace.Closeds a.family.X := ⊤
    let i := (vanishingIdeal S).subschemeι
    Function.Bijective (fun y : {y : Spec (CommRingCat.of L) ⟶ (vanishingIdeal S).subscheme //
      y ≫ i ≫ a.family.π = b ∧ i (y (IsLocalRing.closedPoint L)) ∈ a.family.total} =>
      (⟨y.val ≫ i, (Category.assoc y.val i a.family.π).trans y.property.1, y.property.2⟩ :
        {x : Spec (CommRingCat.of L) ⟶ a.family.X //
          x ≫ a.family.π = b ∧ x (IsLocalRing.closedPoint L) ∈ a.family.total})) := by
  intro S i
  constructor
  · intro y z h
    apply Subtype.ext
    apply (cancel_mono i).mp
    exact congrArg Subtype.val h
  · intro x
    have all : Set.range i = Set.univ := by
      unfold i
      rw [range_subschemeι,coe_support_vanishingIdeal]
      rfl
    obtain ⟨y,hy⟩ := closed_factor x.val i (by rw [all]; exact Set.subset_univ _)
    refine ⟨⟨y,?_,?_⟩,Subtype.ext hy⟩
    · rw [← Category.assoc,hy]
      exact x.property.1
    · rw [← Scheme.Hom.comp_apply,hy]
      exact x.property.2

#print axioms reductionFieldFibreNative21
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
