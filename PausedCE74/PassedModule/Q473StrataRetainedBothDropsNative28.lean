import Q473StrataReducedRetainedDropNative28
import AtlasPowerBase
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
set_option backward.isDefEq.respectTransparency false

open ChildTags
theorem retainedBothDropsNative28 {k : Type} [Field k] (a : Ranked k) (ha : AtlasLocal a)
    [IsIntegral a.family.B] [PerfectField a.family.B.functionField]
    [AlgebraicGeometry.IsReduced a.family.X]
    (parent : a.family.B.Opens) (mem : genericPoint a.family.B ∈ parent) (d n : ℕ)
    (baseDim : topologicalKrullDim a.family.B ≤ n) :
    let Y := pullback a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))
    let f := pullback.fst a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))
    topologicalKrullDim ↥Y < d →
    ∃ (V : {C : ↥(irreducibleComponents ↥(pullback a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B)))) //
      ¬ topologicalKrullDim ↥C.val < d.pred} → a.family.X.Opens) (W : a.family.B.Opens),
      genericPoint a.family.B ∈ W ∧ W ≤ parent ∧
      topologicalKrullDim ↥((W : Set a.family.B)ᶜ) < n ∧
      (∀ {T : Type} [TopologicalSpace T] (g : T → ↥((W : Set a.family.B)ᶜ)),
        Topology.IsInducing g → topologicalKrullDim T < n) ∧ (∀ i, Smooth ((V i).ι ≫ a.family.π)) ∧
      (∀ i, pullback.fst a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B)) i.val.property.1.genericPoint ∈
        ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B))) ∧
      (∀ i, (pullback.fst a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))) ⁻¹'
        ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B)) ⊆ i.val.val) ∧
      (∀ i j, i ≠ j → Disjoint ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B))
        ((V j : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B))) ∧
      let U : Set ↥Y := ⋃ i, f ⁻¹' ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B))
      IsOpen U ∧ topologicalKrullDim ↥(Uᶜ : Set ↥Y) < d.pred ∧
      ∀ {T : Type} [TopologicalSpace T] (g : T → ↥Y), Topology.IsInducing g →
        (∀ t, g t ∉ U) → topologicalKrullDim T < d.pred := by
  intro Y f bound
  obtain ⟨V,W,hw,sub,rest⟩ := reducedRetainedDropNative28 a ha parent mem d bound
  have drop : topologicalKrullDim ↥((W : Set a.family.B)ᶜ) < n :=
    complement_dim_lt baseDim W.isOpen ⟨genericPoint a.family.B,hw⟩
  refine ⟨V,W,hw,sub,drop,?_,rest⟩
  intro T inst g hg
  exact lt_of_le_of_lt hg.topologicalKrullDim_le drop

#print axioms retainedBothDropsNative28
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
