import Q473StrataReviewAB
import ComponentUniform68
import AtlasBaseOpen
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
set_option backward.isDefEq.respectTransparency false

private theorem localPresentationNative28 {k : Type} [Field k] (a : Ranked k)
    (ha : AtlasLocal a) : LocallyOfFinitePresentation a.family.π := by
  haveI := ha.t
  haveI := ha.π
  haveI : IsLocallyNoetherian a.family.B := LocallyOfFiniteType.isLocallyNoetherian a.family.t
  infer_instance

theorem atlasRetainedDrop92 {k : Type} [Field k] (a : Ranked k) (ha : AtlasLocal a)
    [IsIntegral a.family.B]
    (parent : a.family.B.Opens) (mem : genericPoint a.family.B ∈ parent) (d : ℕ)
    (hit : letI : LocallyOfFinitePresentation a.family.π := localPresentationNative28 a ha
           ∀ C : ↥(irreducibleComponents ↥(pullback a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B)))),
      ¬ topologicalKrullDim ↥C.val < d.pred →
      C.property.1.genericPoint ∈ (pullback.snd a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))).smoothLocus) :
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
  intro Y f bound
  haveI := ha.t
  haveI := ha.π
  haveI := ha.compact
  haveI := ha.compactBase
  haveI : IsLocallyNoetherian a.family.B := LocallyOfFiniteType.isLocallyNoetherian a.family.t
  haveI : IsLocallyNoetherian a.family.X := LocallyOfFiniteType.isLocallyNoetherian a.family.π
  haveI : AlgebraicGeometry.IsNoetherian a.family.X := by constructor
  haveI : AlgebraicGeometry.IsNoetherian a.family.B := by constructor
  letI : NoetherianSpace ↥Y := f.isEmbedding.isInducing.noetherianSpace
  obtain ⟨V,W,hw,sub,sm,live,inside,disj⟩ := shrinkAtlasLocal90 a ha parent mem d hit
  refine ⟨V,W,hw,sub,sm,live,inside,disj,?_⟩
  let U : Set ↥Y := ⋃ i, f ⁻¹' ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B))
  have op : IsOpen U := isOpen_iUnion fun i =>
    ((V i).isOpen.inter (W.isOpen.preimage a.family.π.continuous)).preimage f.continuous
  have drop : topologicalKrullDim ↥(Uᶜ : Set ↥Y) < d.pred := by
    apply Q473.Strata.componentUniform68 U op d bound
    intro C hc high
    let i : {C : ↥(irreducibleComponents ↥Y) // ¬ topologicalKrullDim ↥C.val < d.pred} :=
      ⟨⟨C,hc⟩,high⟩
    have memC : hc.1.genericPoint ∈ C :=
      (hc.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ hc)).le
        (subset_closure (Set.mem_singleton _))
    exact ⟨_,memC,Set.mem_iUnion.mpr ⟨i,live i⟩⟩
  refine ⟨op,drop,?_⟩
  intro T inst g hg avoid
  have hg' : Topology.IsInducing (fun t => (⟨g t,avoid t⟩ : ↥(Uᶜ : Set ↥Y))) := by
    apply (Topology.IsInducing.of_comp_iff Topology.IsInducing.subtypeVal).mp
    exact hg
  exact lt_of_le_of_lt hg'.topologicalKrullDim_le drop

#print axioms atlasRetainedDrop92
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
