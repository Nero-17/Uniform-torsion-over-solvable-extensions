import Q473Plus.Effect.ChartPoint
import Q473Plus.Effect.DescendOpen
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
variable {K L : Type} [Field K] [Field L] {a : Ranked K} {n : ℕ} (C : SeedAtlas a n)

theorem shrink_affine (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {Y T D : Scheme.{0}} [IrreducibleSpace Y]
    (j : Y ⟶ pullback (a.family.powers.q n ≫ a.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (k : D ⟶ T) [IsOpenImmersion k] [Nonempty D] :
    ∃ (U : Y.Opens) (hU : IsAffineOpen U), Nonempty U ∧
      IsDominant (hU.fromSpec ≫ p) ∧
      Set.range (hU.fromSpec ≫ j ≫ pullback.fst _ f) ⊆ Set.range C.chart ∧
      Set.range (hU.fromSpec ≫ p) ⊆ Set.range k := by
  let q := j ≫ pullback.fst _ f
  have qo : IsOpenMap q :=
    (pullback.fst _ f).isOpenMap.comp j.isOpenMap
  have op := k.isOpenEmbedding.isOpen_range.preimage p.continuous
  obtain ⟨_,hx,y,rfl⟩ := p.denseRange.inter_open_nonempty _
    k.isOpenEmbedding.isOpen_range (Set.range_nonempty k)
  obtain ⟨_,⟨w,hw,rfl⟩,z,hz⟩ := C.dense.inter_open_nonempty _
    (qo _ op) (Set.Nonempty.image q (show (p ⁻¹' Set.range k).Nonempty from ⟨y,hx⟩))
  obtain ⟨_,⟨U,hU,rfl⟩,hu,sub⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (show w ∈ (p ⁻¹' Set.range k) ∩ (q ⁻¹' Set.range C.chart) from ⟨hw,z,hz⟩)
    (op.inter (C.chart.isOpenEmbedding.isOpen_range.preimage q.continuous))
  have dom : IsDominant hU.fromSpec := by
    rw [isDominant_iff,DenseRange,hU.range_fromSpec]
    exact U.isOpen.dense ⟨w,hu⟩
  refine ⟨U,hU,⟨⟨w,hu⟩⟩,inferInstance,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact (sub (show hU.fromSpec x ∈ (U : Set Y) by rw [← hU.range_fromSpec]; exact ⟨x,rfl⟩)).2
  · rintro _ ⟨x,rfl⟩
    exact (sub (show hU.fromSpec x ∈ (U : Set Y) by rw [← hU.range_fromSpec]; exact ⟨x,rfl⟩)).1

theorem shrink_affine_maps (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {Y T : Scheme.{0}} [IrreducibleSpace Y]
    (j : Y ⟶ pullback (a.family.powers.q n ≫ a.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : p ≫ t = j ≫ pullback.snd _ f)
    {B : Type} [CommRing B] [Nontrivial B] (k : Spec (CommRingCat.of B) ⟶ T) [IsOpenImmersion k] :
    ∃ (U : Y.Opens) (hU : IsAffineOpen U) (φ : C.R →+* Γ(Y,U)) (σ : B →+* Γ(Y,U)),
      Nonempty U ∧ IsDominant (Spec.map (CommRingCat.ofHom σ) ≫ k) ∧
      (hU.fromSpec ≫ j) ≫ pullback.fst _ f = Spec.map (CommRingCat.ofHom φ) ≫ C.chart ∧
      (Spec.map (CommRingCat.ofHom σ) ≫ k) ≫ t = (hU.fromSpec ≫ j) ≫ pullback.snd _ f := by
  obtain ⟨U,hU,ne,dom,h₁,h₂⟩ := shrink_affine C f j p k
  let r := IsOpenImmersion.lift C.chart _ h₁
  let s := IsOpenImmersion.lift k _ h₂
  have er : Spec.map (Spec.preimage r) ≫ C.chart = hU.fromSpec ≫ j ≫ pullback.fst _ f := by
    rw [Spec.map_preimage]
    exact IsOpenImmersion.lift_fac _ _ _
  have es : Spec.map (Spec.preimage s) ≫ k = hU.fromSpec ≫ p := by
    rw [Spec.map_preimage]
    exact IsOpenImmersion.lift_fac _ _ _
  refine ⟨U,hU,(Spec.preimage r).hom,(Spec.preimage s).hom,ne,?_,?_,?_⟩
  · exact es.symm ▸ dom
  · exact (Category.assoc _ _ _).trans er.symm
  · exact (congrArg (fun u => u ≫ t) es).trans (by rw [Category.assoc,compat,Category.assoc])
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
