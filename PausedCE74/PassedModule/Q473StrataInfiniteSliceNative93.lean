import Q473StrataReductionSliceCountNative81
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry Topology Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false

theorem infiniteForgetNative93 {A B : Type*} (f : A → B)
    (hf : Function.Injective f) (P : A → Prop) (h : Infinite {a : A // P a}) : Infinite B := by
  letI := h
  exact Infinite.of_injective (fun a : {a : A // P a} => f a.val)
    (fun _ _ he => Subtype.ext (hf he))
theorem infiniteSliceNative93 {K L : Type} [Field K] [Field L]
    (a : Ranked K) (b : Spec (CommRingCat.of L) ⟶ a.family.B)
    (U : Set a.family.X) :
    let S : TopologicalSpace.Closeds a.family.X := ⊤
    let i := (vanishingIdeal S).subschemeι
    let Y := {y : Spec (CommRingCat.of L) ⟶ (vanishingIdeal S).subscheme //
      y ≫ i ≫ a.family.π = b ∧ i (y (IsLocalRing.closedPoint L)) ∈ a.family.total}
    let X := {x : Spec (CommRingCat.of L) ⟶ a.family.X //
      x ≫ a.family.π = b ∧ x (IsLocalRing.closedPoint L) ∈ a.family.total}
    let R := {y : Y // i (y.val (IsLocalRing.closedPoint L)) ∈ U}
    Infinite R → Infinite X := by
  intro S i Y X R hr
  let f : Y → X := fun y =>
    ⟨y.val ≫ i,(Category.assoc y.val i a.family.π).trans y.property.1,y.property.2⟩
  have hf : Function.Bijective f := reductionFieldFibreNative21 a b
  exact infiniteForgetNative93 f hf.1 (fun y => i (y.val (IsLocalRing.closedPoint L)) ∈ U) hr

#print axioms infiniteSliceNative93
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
