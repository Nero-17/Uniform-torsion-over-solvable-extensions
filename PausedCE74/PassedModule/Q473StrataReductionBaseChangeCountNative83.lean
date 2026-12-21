import Q473StrataReductionOpenClosedNative83
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem restrictedPullbackNative83 {X B T D : Scheme}
    (π : X ⟶ B) (u : T ⟶ B) (b : D ⟶ T) (P : (D ⟶ X) → Prop) :
    Function.Bijective (fun z : {z : D ⟶ pullback π u //
      z ≫ pullback.snd π u = b ∧ P (z ≫ pullback.fst π u)} =>
      (⟨z.val ≫ pullback.fst π u,by
        rw [Category.assoc,pullback.condition,← Category.assoc,z.property.1],
        z.property.2⟩ : {x : D ⟶ X // x ≫ π = b ≫ u ∧ P x})) := by
  constructor
  · intro z w he
    apply Subtype.ext
    apply pullback.hom_ext
    · exact congrArg Subtype.val he
    · exact z.property.1.trans w.property.1.symm
  · intro x
    refine ⟨⟨pullback.lift x.val b x.property.1,by simp,?_⟩,?_⟩
    · rw [pullback.lift_fst]
      exact x.property.2
    · apply Subtype.ext
      exact pullback.lift_fst _ _ _

theorem reductionBaseChangeCountNative83 {K L : Type} [Field K] [Field L]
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
    Finite O → Finite C → Finite Z ∧ Nat.card Z = Nat.card O + Nat.card C := by
  intro D π S i Y Z O C ho hc
  let X := {x : D ⟶ a.family.X // x ≫ π = b ≫ u ∧ x (IsLocalRing.closedPoint L) ∈ a.family.total}
  let f : Y → X := fun y =>
    ⟨y.val ≫ i,(Category.assoc y.val i π).trans y.property.1,y.property.2⟩
  have hf : Function.Bijective f := reductionFieldFibreNative21 a (b ≫ u)
  let g : Z → X := fun z => ⟨z.val ≫ pullback.fst π u,by
    rw [Category.assoc,pullback.condition,← Category.assoc,z.property.1],z.property.2⟩
  have hg : Function.Bijective g := restrictedPullbackNative83 π u b
    (fun x => x (IsLocalRing.closedPoint L) ∈ a.family.total)
  let e : Y ≃ Z := (Equiv.ofBijective f hf).trans (Equiv.ofBijective g hg).symm
  exact splitCountsNative83 e e.bijective (fun y => i (y.val (IsLocalRing.closedPoint L)) ∈ U) ho hc

#print axioms reductionBaseChangeCountNative83
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
