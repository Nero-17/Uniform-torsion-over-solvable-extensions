import Q473StrataReductionFieldFibreNative21
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry Topology Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false

theorem splitCountsNative83 {A B : Type*} (f : A → B) (hf : Function.Bijective f)
    (P : A → Prop) (h₁ : Finite {a : A // P a}) (h₂ : Finite {a : A // ¬ P a}) :
    Finite B ∧ Nat.card B = Nat.card {a : A // P a} + Nat.card {a : A // ¬ P a} := by
  classical
  letI := h₁
  letI := h₂
  let e : ({a : A // P a} ⊕ {a : A // ¬ P a}) ≃ B :=
    (Equiv.sumCompl P).trans (Equiv.ofBijective f hf)
  refine ⟨Finite.of_injective e.symm e.symm.injective,?_⟩
  rw [← Nat.card_congr e,Nat.card_sum]

theorem reductionOpenClosedNative83 {K L : Type} [Field K] [Field L]
    (a : Ranked K) (b : Spec (CommRingCat.of L) ⟶ a.family.B)
    (U : a.family.X.Opens) :
    let S : TopologicalSpace.Closeds a.family.X := ⊤
    let i := (vanishingIdeal S).subschemeι
    let Y := {y : Spec (CommRingCat.of L) ⟶ (vanishingIdeal S).subscheme //
      y ≫ i ≫ a.family.π = b ∧ i (y (IsLocalRing.closedPoint L)) ∈ a.family.total}
    let X := {x : Spec (CommRingCat.of L) ⟶ a.family.X //
      x ≫ a.family.π = b ∧ x (IsLocalRing.closedPoint L) ∈ a.family.total}
    let O := {y : Y // i (y.val (IsLocalRing.closedPoint L)) ∈ U}
    let Z := {y : Y // i (y.val (IsLocalRing.closedPoint L)) ∉ U}
    Finite O → Finite Z → Finite X ∧ Nat.card X = Nat.card O + Nat.card Z := by
  intro S i Y X O Z ho hz
  let f : Y → X := fun y =>
    ⟨y.val ≫ i,(Category.assoc y.val i a.family.π).trans y.property.1,y.property.2⟩
  have hf : Function.Bijective f := reductionFieldFibreNative21 a b
  exact splitCountsNative83 f hf (fun y => i (y.val (IsLocalRing.closedPoint L)) ∈ U) ho hz

#print axioms reductionOpenClosedNative83
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
