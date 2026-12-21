import Q473StrataRetainedBaseChangeBoundNative93
import Q473StrataReducedRetainedDropNative28
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
theorem retainedParentNative93 {k : Type} [Field k] (a : Ranked k) (ha : AtlasLocal a)
    [IsIntegral a.family.B] [PerfectField a.family.B.functionField]
    [AlgebraicGeometry.IsReduced a.family.X]
    (parent : a.family.B.Opens) (mem : genericPoint a.family.B ∈ parent) (d : ℕ) :
    let Y := pullback a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))
    let f := pullback.fst a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))
    topologicalKrullDim ↥Y < d →
    ∃ (V : {C : ↥(irreducibleComponents ↥(pullback a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B)))) //
      ¬ topologicalKrullDim ↥C.val < d.pred} → a.family.X.Opens) (W : a.family.B.Opens),
      genericPoint a.family.B ∈ W ∧ W ≤ parent ∧ (∀ i, Smooth ((V i).ι ≫ a.family.π)) ∧
      (∀ i, pullback.fst a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B)) i.val.property.1.genericPoint ∈
        ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B))) ∧
      (∀ i, (pullback.fst a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))) ⁻¹'
        ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B)) ⊆ i.val.val) ∧
      (∀ i j, i ≠ j → Disjoint ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B))
        ((V j : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B))) ∧
      let U : Set ↥Y := ⋃ i, f ⁻¹' ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B))
      IsOpen U ∧ topologicalKrullDim ↥(Uᶜ : Set ↥Y) < d.pred ∧
      let J := {C : ↥(irreducibleComponents ↥Y) // ¬ topologicalKrullDim ↥C.val < d.pred}
      let R := fun j : J => (V j : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B)
      ∀ [Fintype J] {L : Type} [Field L] (b : Spec (CommRingCat.of L) ⟶ a.family.B)
        (bound : J → ℕ) (residual : ℕ),
        let S : Closeds a.family.X := ⊤
        let i := (vanishingIdeal S).subschemeι
        let A := {y : Spec (CommRingCat.of L) ⟶ (vanishingIdeal S).subscheme //
          y ≫ i ≫ a.family.π = b ∧ i (y (IsLocalRing.closedPoint L)) ∈ a.family.total}
        let B := {x : Spec (CommRingCat.of L) ⟶ a.family.X //
          x ≫ a.family.π = b ∧ x (IsLocalRing.closedPoint L) ∈ a.family.total}
        let ev := fun y : A => i (y.val (IsLocalRing.closedPoint L))
        let C := {y : A // ev y ∉ ⋃ j, R j}
        (∀ j, Finite {y : A // ev y ∈ R j} ∧ Nat.card {y : A // ev y ∈ R j} ≤ bound j) →
          Finite C → Nat.card C ≤ residual → Finite B ∧ Nat.card B ≤ (∑ j, bound j) + residual := by
  intro Y f dim
  obtain ⟨V,W,hw,sub,sm,live,inside,disj,op,drop,_⟩ :=
    reducedRetainedDropNative28 a ha parent mem d dim
  refine ⟨V,W,hw,sub,sm,live,inside,disj,op,drop,?_⟩
  intro J R fi L fl b bound residual S i A B ev C pieces hc hb
  let forget : A → B := fun y =>
    ⟨y.val ≫ i,(Category.assoc y.val i a.family.π).trans y.property.1,y.property.2⟩
  have hforget : Function.Bijective forget := reductionFieldFibreNative21 a b
  obtain ⟨ho,eq⟩ := disjointSlicesNative93 ev R disj (fun j => (pieces j).1)
  obtain ⟨hf,hcard⟩ := splitCountsNative83 forget hforget (fun y => ev y ∈ ⋃ j, R j) ho hc
  refine ⟨hf,hcard.le.trans ?_⟩
  exact Nat.add_le_add (eq.le.trans (Finset.sum_le_sum fun j _ => (pieces j).2)) hb

#print axioms retainedParentNative93
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
