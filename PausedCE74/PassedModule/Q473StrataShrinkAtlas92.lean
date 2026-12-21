import Q473StrataReviewAB
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
set_option backward.isDefEq.respectTransparency false

theorem shrinkAtlasFinite92 {k : Type} [Field k] (a : Ranked k) (ha : AtlasLocal a)
    [IsIntegral a.family.B] [LocallyOfFinitePresentation a.family.π]
    (parent : a.family.B.Opens) (mem : genericPoint a.family.B ∈ parent) (d : ℕ)
    (hit : ∀ C : ↥(irreducibleComponents ↥(pullback a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B)))),
      ¬ topologicalKrullDim ↥C.val < d.pred →
      C.property.1.genericPoint ∈ (pullback.snd a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))).smoothLocus) :
    ∃ (V : {C : ↥(irreducibleComponents ↥(pullback a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B)))) //
      ¬ topologicalKrullDim ↥C.val < d.pred} → a.family.X.Opens) (W : a.family.B.Opens),
      genericPoint a.family.B ∈ W ∧ W ≤ parent ∧ (∀ i, Smooth ((V i).ι ≫ a.family.π)) ∧
      (∀ i, pullback.fst a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B)) i.val.property.1.genericPoint ∈
        ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B))) ∧
      (∀ i, (pullback.fst a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))) ⁻¹'
        ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B)) ⊆ i.val.val) ∧
      (∀ i j, i ≠ j → Disjoint ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B))
        ((V j : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B))) ∧
      (∀ i, AtlasFiniteSet (X := a.family.X)
        ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B))) ∧
      AtlasFiniteSet (X := a.family.X)
        (⋃ i, ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B))) := by
  obtain ⟨V,W,hw,sub,sm,pt,inc,dis⟩ := shrinkAtlasLocal90 a ha parent mem d hit
  have atlas : ∀ U : Set ↥a.family.X, IsOpen U → AtlasFiniteSet (X := a.family.X) U := by
    intro U ho
    refine ⟨Unit, inferInstance, fun _ => ⟨U,ho⟩, fun _ => ⊤, ?_⟩
    intro x
    constructor
    · exact fun hx => ⟨(), hx, Set.mem_univ _⟩
    · rintro ⟨_,hx,_⟩
      exact hx
  have op : ∀ i, IsOpen ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B)) :=
    fun i => (V i).isOpen.inter (W.isOpen.preimage a.family.π.continuous)
  exact ⟨V,W,hw,sub,sm,pt,inc,dis,fun i => atlas _ (op i),atlas _ (isOpen_iUnion op)⟩

#print axioms shrinkAtlasFinite92
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
