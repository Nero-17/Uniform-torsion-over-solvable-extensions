import s04_1240_3_smooth_components
import Q473Plus.Effect.SmoothReduced

namespace Q473.Smooth1240
open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {K : Type} [Field K] {Y : Scheme.{0}}
  (π : Y ⟶ Spec (CommRingCat.of K)) [Smooth π] [QuasiCompact π]

include π in
theorem component_open (C : Set Y) (hc : C ∈ irreducibleComponents Y) : IsOpen C := by
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace π
  haveI : AlgebraicGeometry.IsNoetherian Y :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian π }
  have hf : (irreducibleComponents Y).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have he : Cᶜ = ⋃₀ (irreducibleComponents Y \ {C}) := by
    ext x
    constructor
    · intro hx
      refine ⟨irreducibleComponent x,
        ⟨irreducibleComponent_mem_irreducibleComponents x, ?_⟩, mem_irreducibleComponent⟩
      intro heq
      change irreducibleComponent x = C at heq
      apply hx
      rw [← heq]
      exact mem_irreducibleComponent
    · rintro ⟨D, ⟨hd, hne⟩, hx⟩ hxc
      exact Set.disjoint_left.mp (smooth_components π hd hc hne) hx hxc
  rw [← isClosed_compl_iff, he]
  exact hf.sdiff.isClosed_sUnion fun D hd => isClosed_of_mem_irreducibleComponents D hd.1

include π in
theorem integral_component_cover :
    ∃ 𝒰 : Scheme.OpenCover.{0} Y, (∀ i, AlgebraicGeometry.IsIntegral (𝒰.X i)) ∧
      Set.range (fun i => Set.range (𝒰.f i)) = irreducibleComponents Y := by
  let U : (irreducibleComponents Y) → Y.Opens :=
    fun C => ⟨C.val, component_open π C.val C.property⟩
  have cov : IsOpenCover U := by
    apply IsOpenCover.mk
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨⟨irreducibleComponent x,
      irreducibleComponent_mem_irreducibleComponents x⟩, mem_irreducibleComponent⟩
  refine ⟨Y.openCoverOfIsOpenCover U cov, ?_, ?_⟩
  · change ∀ C : irreducibleComponents Y, AlgebraicGeometry.IsIntegral (U C).toScheme
    intro C
    change AlgebraicGeometry.IsIntegral (U C).toScheme
    haveI : IrreducibleSpace (U C) :=
      isIrreducible_iff_irreducibleSpace.mp C.property.1
    haveI : AlgebraicGeometry.IsReduced (U C).toScheme :=
      Q473Plus.Effect.RankTables.smoothReduced ((U C).ι ≫ π)
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  · change Set.range (fun C : irreducibleComponents Y => Set.range (U C).ι) = _
    ext D
    constructor
    · rintro ⟨C, rfl⟩
      change Set.range (U C).ι ∈ irreducibleComponents Y
      rw [Scheme.Opens.range_ι (U C)]
      exact C.property
    · intro hd
      exact ⟨⟨D, hd⟩, Scheme.Opens.range_ι _⟩

end Q473.Smooth1240
