import Q473StrataReductionFieldFibreNative21
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry Topology Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false

theorem restrictedFibreCountNative81 {A B : Type*} (f : A → B)
    (hf : Function.Bijective f) (P : B → Prop) :
    (Finite {a : A // P (f a)} ↔ Finite {b : B // P b}) ∧
    Nat.card {a : A // P (f a)} = Nat.card {b : B // P b} ∧
    (Nonempty {a : A // P (f a)} ↔ Nonempty {b : B // P b}) := by
  let F : {a : A // P (f a)} → {b : B // P b} := fun a => ⟨f a.val,a.property⟩
  have hF : Function.Bijective F := by
    constructor
    · intro a b h
      exact Subtype.ext (hf.1 (congrArg Subtype.val h))
    · rintro ⟨b,hb⟩
      obtain ⟨a,ha⟩ := hf.2 b
      subst b
      exact ⟨⟨a,hb⟩,rfl⟩
  let e := Equiv.ofBijective F hF
  refine ⟨⟨?_,?_⟩,Nat.card_congr e,Nonempty.map e,Nonempty.map e.symm⟩
  · intro h
    letI := h
    exact Finite.of_injective e.symm e.symm.injective
  · intro h
    letI := h
    exact Finite.of_injective e e.injective

theorem reductionSliceCountNative81 {K L : Type} [Field K] [Field L]
    (a : Ranked K) (b : Spec (CommRingCat.of L) ⟶ a.family.B)
    (U : Set a.family.X) :
    let S : TopologicalSpace.Closeds a.family.X := ⊤
    let i := (vanishingIdeal S).subschemeι
    let Y := {y : Spec (CommRingCat.of L) ⟶ (vanishingIdeal S).subscheme //
      y ≫ i ≫ a.family.π = b ∧ i (y (IsLocalRing.closedPoint L)) ∈ a.family.total}
    let X := {x : Spec (CommRingCat.of L) ⟶ a.family.X //
      x ≫ a.family.π = b ∧ x (IsLocalRing.closedPoint L) ∈ a.family.total}
    let R := {y : Y // i (y.val (IsLocalRing.closedPoint L)) ∈ U}
    let T := {x : X // x.val (IsLocalRing.closedPoint L) ∈ U}
    (Finite R ↔ Finite T) ∧ Nat.card R = Nat.card T ∧ (Nonempty R ↔ Nonempty T) := by
  intro S i Y X R T
  let f : Y → X := fun y =>
    ⟨y.val ≫ i,(Category.assoc y.val i a.family.π).trans y.property.1,y.property.2⟩
  have hf : Function.Bijective f := reductionFieldFibreNative21 a b
  exact restrictedFibreCountNative81 f hf (fun x => x.val (IsLocalRing.closedPoint L) ∈ U)

#print axioms reductionSliceCountNative81
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
