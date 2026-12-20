import Mathlib.AlgebraicGeometry.Birational.Dominant
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

theorem changeDominantTarget {W Y Z V S : Scheme.{0}} [IsIntegral W]
    (w : W ⟶ S) (y : Y ⟶ S) (z : Z ⟶ S)
    (f : W.RationalMap Y) [f.IsDominant] [f.IsOver w y]
    (i : V ⟶ Y) [IsOpenImmersion i] [Nonempty V]
    (j : V ⟶ Z) [IsDominant j] (compat : i ≫ y = j ≫ z) :
    ∃ g : W.RationalMap Z, g.IsDominant ∧ g.IsOver w z := by
  obtain ⟨p,hp,eq⟩ := f.exists_partialMap_over w y
  have dom : IsDominant p.hom := p.isDominant_toRationalMap_iff.mp (eq.symm ▸ ‹f.IsDominant›)
  let U := p.hom ⁻¹ᵁ i.opensRange
  let k := U.ι ≫ p.domain.ι
  obtain ⟨_,⟨a,rfl⟩,x,hx⟩ := p.hom.denseRange.inter_open_nonempty _ i.isOpenEmbedding.isOpen_range
    (Set.range_nonempty _)
  have ne : Nonempty U := ⟨⟨x,⟨a,hx.symm⟩⟩⟩
  have hd : Dense (k.opensRange : Set W) := k.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty k)
  have le : k.opensRange ≤ p.domain := by
    rintro _ ⟨t,rfl⟩
    exact t.val.property
  let q := p.restrict k.opensRange hd le
  have dq : IsDominant q.hom := p.isDominant_restrict_hom _ hd le
  have sub : Set.range q.hom ⊆ Set.range i := by
    rintro _ ⟨⟨_,⟨t,rfl⟩⟩,rfl⟩
    have eqt : (W.homOfLE le) ⟨k t,⟨t,rfl⟩⟩ = t.val := by
      apply p.domain.ι.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      change k.opensRange.ι ⟨k t,⟨t,rfl⟩⟩ = p.domain.ι (U.ι t)
      rw [Scheme.Opens.ι_apply]
      rfl
    change p.hom ((W.homOfLE le) ⟨k t,⟨t,rfl⟩⟩) ∈ Set.range i
    rw [eqt]
    exact t.property
  let u := IsOpenImmersion.lift i q.hom sub
  have fac : u ≫ i = q.hom := IsOpenImmersion.lift_fac _ _ _
  have du : IsDominant u := by
    have : IsDominant (u ≫ i) := by rw [fac]; exact dq
    exact IsDominant.of_comp_of_isOpenImmersion u i
  let t : W.PartialMap Z := ⟨k.opensRange,hd,u ≫ j⟩
  refine ⟨t.toRationalMap,t.isDominant_toRationalMap_iff.mpr ?_,⟨t,⟨?_⟩,rfl⟩⟩
  · exact inferInstanceAs (IsDominant (u ≫ j))
  · change (u ≫ j) ≫ z = q.domain.ι ≫ w
    rw [Category.assoc,← compat,← Category.assoc,fac]
    exact q.over w y
#print axioms changeDominantTarget
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags




