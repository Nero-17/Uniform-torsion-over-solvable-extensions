import AtlasRetainedDrop92
import Q473StrataReviewAC
import Q473StrataReducedStalk94
import ComponentDense92
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
set_option backward.isDefEq.respectTransparency false

theorem reducedRetainedDropNative28 {k : Type} [Field k] (a : Ranked k) (ha : AtlasLocal a)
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
      ∀ {T : Type} [TopologicalSpace T] (g : T → ↥Y), Topology.IsInducing g →
        (∀ t, g t ∉ U) → topologicalKrullDim T < d.pred := by
  haveI : AlgebraicGeometry.IsReduced
      (pullback a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))) :=
    reducedStalkBase94 a.family.π (genericPoint a.family.B)
  haveI := ha.t
  haveI := ha.π
  haveI := ha.compact
  haveI := ha.compactBase
  haveI : IsLocallyNoetherian a.family.B := LocallyOfFiniteType.isLocallyNoetherian a.family.t
  haveI : IsLocallyNoetherian a.family.X := LocallyOfFiniteType.isLocallyNoetherian a.family.π
  haveI : AlgebraicGeometry.IsNoetherian a.family.X := by constructor
  haveI : AlgebraicGeometry.IsNoetherian a.family.B := by constructor
  let b : Spec (CommRingCat.of a.family.B.functionField) ⟶ a.family.B :=
    a.family.B.fromSpecStalk (genericPoint a.family.B)
  let Y := pullback a.family.π b
  letI : NoetherianSpace ↥Y :=
    (pullback.fst a.family.π b).isEmbedding.isInducing.noetherianSpace
  have den := Scheme.Hom.dense_smoothLocus_of_perfectField
    (K := a.family.B.functionField) (pullback.snd a.family.π b)
  have hit : ∀ C : ↥(irreducibleComponents ↥Y), ¬ topologicalKrullDim ↥C.val < d.pred → C.property.1.genericPoint ∈ (pullback.snd a.family.π b).smoothLocus := by
    intro C _
    have gen := C.property.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ C.property)
    have hx : IsGenericPoint C.property.1.genericPoint C.val := gen
    let W : Set Y := Set.univ ∩ (⋃₀ (irreducibleComponents ↥Y \ {C.val}))ᶜ
    have wo : IsOpen W := (componentGenericAvoid C.property hx isOpen_univ (Set.mem_univ _)).1
    have hw : C.property.1.genericPoint ∈ W := by
      refine ⟨Set.mem_univ _, ?_⟩
      intro hm
      obtain ⟨D, hd, hxd⟩ := Set.mem_sUnion.mp hm
      have sub : C.val ⊆ D :=
        (hx.mem_closed_set_iff (isClosed_of_mem_irreducibleComponents D hd.1)).mp hxd
      exact hd.2 (Set.mem_singleton_iff.mpr (Set.Subset.antisymm (C.property.2 hd.1.1 sub) sub))
    have sub : W ⊆ C.val := by
      intro z hz
      have he : irreducibleComponent z = C.val := by
        by_contra hne
        exact hz.2 (Set.mem_sUnion.mpr ⟨irreducibleComponent z,
          ⟨irreducibleComponent_mem_irreducibleComponents z, hne⟩, mem_irreducibleComponent⟩)
      rw [← he]
      exact mem_irreducibleComponent
    exact denseOpenAtGeneric89 gen (pullback.snd a.family.π b).smoothLocus.isOpen den wo hw sub
  exact atlasRetainedDrop92 a ha parent mem d hit

#print axioms reducedRetainedDropNative28
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

