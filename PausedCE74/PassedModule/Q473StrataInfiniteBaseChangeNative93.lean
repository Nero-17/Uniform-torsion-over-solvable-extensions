import Q473StrataReductionBaseChangeCountNative83
import Q473StrataInfiniteSliceNative93
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
theorem infiniteBaseChangeNative93 {K L : Type} [Field K] [Field L]
    (a : Ranked K) {T : Scheme} (u : T ⟶ a.family.B)
    (b : Spec (CommRingCat.of L) ⟶ T) (U : Set a.family.X) :
    let D := Spec (CommRingCat.of L)
    let π := a.family.π
    let S : TopologicalSpace.Closeds a.family.X := ⊤
    let i := (vanishingIdeal S).subschemeι
    let Y := {y : D ⟶ (vanishingIdeal S).subscheme //
      y ≫ i ≫ π = b ≫ u ∧ i (y (IsLocalRing.closedPoint L)) ∈ a.family.total}
    let Z := {z : D ⟶ pullback π u // z ≫ pullback.snd π u = b ∧
      (z ≫ pullback.fst π u) (IsLocalRing.closedPoint L) ∈ a.family.total}
    let O := {y : Y // i (y.val (IsLocalRing.closedPoint L)) ∈ U}
    let C := {y : Y // i (y.val (IsLocalRing.closedPoint L)) ∉ U}
    Infinite O ∨ Infinite C → Infinite Z := by
  intro D π S i Y Z O C h
  let X := {x : D ⟶ a.family.X // x ≫ π = b ≫ u ∧ x (IsLocalRing.closedPoint L) ∈ a.family.total}
  let f : Y → X := fun y =>
    ⟨y.val ≫ i,(Category.assoc y.val i π).trans y.property.1,y.property.2⟩
  have hf : Function.Bijective f := reductionFieldFibreNative21 a (b ≫ u)
  let g : Z → X := fun z => ⟨z.val ≫ pullback.fst π u,by
    rw [Category.assoc,pullback.condition,← Category.assoc,z.property.1],z.property.2⟩
  have hg : Function.Bijective g := restrictedPullbackNative83 π u b
    (fun x => x (IsLocalRing.closedPoint L) ∈ a.family.total)
  let e : Y ≃ Z := (Equiv.ofBijective f hf).trans (Equiv.ofBijective g hg).symm
  rcases h with ho | hc
  · exact infiniteForgetNative93 e e.injective
      (fun y => i (y.val (IsLocalRing.closedPoint L)) ∈ U) ho
  · exact infiniteForgetNative93 e e.injective
      (fun y => i (y.val (IsLocalRing.closedPoint L)) ∉ U) hc

#print axioms infiniteBaseChangeNative93
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
