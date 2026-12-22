import Q473Plus.Effect.ShrinkAffine
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
variable {S : Type} [CommRing S] {X Y T D : Scheme.{0}}

theorem shrink_principal [IrreducibleSpace X] [Nonempty Y] [Nonempty D] [Nontrivial S]
    (c : Spec (CommRingCat.of S) ⟶ X) [IsOpenImmersion c]
    (j : Y ⟶ X) [IsOpenImmersion j] (p : Y ⟶ T) [IsDominant p]
    (k : D ⟶ T) [IsOpenImmersion k] :
    ∃ h : S, h ≠ 0 ∧
      let U := (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum S))
      U.Nonempty ∧ Dense U ∧ Dense (c '' U) ∧ c '' U ⊆ j '' (p ⁻¹' Set.range k) := by
  have op := k.isOpenEmbedding.isOpen_range.preimage p.continuous
  obtain ⟨_,hx,y,rfl⟩ := p.denseRange.inter_open_nonempty _
    k.isOpenEmbedding.isOpen_range (Set.range_nonempty k)
  have ne : (p ⁻¹' Set.range k).Nonempty := ⟨y,hx⟩
  have dc : DenseRange c := c.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty c)
  obtain ⟨_,hz,z,rfl⟩ := dc.inter_open_nonempty _ (j.isOpenMap _ op) (ne.image j)
  obtain ⟨_,⟨h,rfl⟩,mem,sub⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := S)).exists_subset_of_mem_open
      (show z ∈ c ⁻¹' (j '' (p ⁻¹' Set.range k)) from hz)
      ((j.isOpenMap _ op).preimage c.continuous)
  have hn : (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum S)).Nonempty := ⟨z,mem⟩
  have dense := (c.isOpenMap _ (PrimeSpectrum.basicOpen h).isOpen).dense (hn.image c)
  refine ⟨h,?_,hn,?_,dense,Set.image_subset_iff.mpr sub⟩
  · rintro rfl
    exact (show (0 : S) ∉ (z : PrimeSpectrum S).asIdeal from mem) (Ideal.zero_mem _)
  · rw [dense_iff_inter_open]
    intro V hv nv
    obtain ⟨_,⟨w,hw,rfl⟩,u,hu,he⟩ :=
      dense.inter_open_nonempty _ (c.isOpenMap _ hv) (nv.image c)
    exact ⟨w,hw,c.isOpenEmbedding.injective he ▸ hu⟩

theorem shrink_principal_lift [IrreducibleSpace X] [Nonempty Y] [Nonempty D] [Nontrivial S]
    (c : Spec (CommRingCat.of S) ⟶ X) [IsOpenImmersion c]
    (j : Y ⟶ X) [IsOpenImmersion j] (p : Y ⟶ T) [IsDominant p]
    (k : D ⟶ T) [IsOpenImmersion k] :
    ∃ (h : S) (u : Spec (CommRingCat.of (Localization.Away h)) ⟶ Y),
      h ≠ 0 ∧ IsDominant (u ≫ p) ∧
      u ≫ j = Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away h))) ≫ c ∧
      Set.range (u ≫ p) ⊆ Set.range k := by
  obtain ⟨h,hn,_,_,dense,sub⟩ := shrink_principal c j p k
  let b := Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away h)))
  have im : Set.range (b ≫ c) = c '' (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum S)) := by
    change Set.range (c ∘ b) = _
    rw [Set.range_comp, show Set.range b = _ from
      PrimeSpectrum.localization_away_comap_range (Localization.Away h) h]
  rw [← im] at sub dense
  let u := IsOpenImmersion.lift j (b ≫ c) (sub.trans (Set.image_subset_range _ _))
  have e : u ≫ j = b ≫ c := IsOpenImmersion.lift_fac _ _ _
  have dom : IsDominant (u ≫ j) := ⟨by rw [e]; exact dense⟩
  have : IsDominant u := IsDominant.of_comp_of_isOpenImmersion u (g := j)
  refine ⟨h,u,hn,inferInstance,e,?_⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨w,hw,he⟩ := sub (show j (u x) ∈ Set.range (b ≫ c) from
    ⟨x,by rw [← e]; rfl⟩)
  change p (u x) ∈ Set.range k
  exact j.isOpenEmbedding.injective he ▸ (show p w ∈ Set.range k from hw)
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
