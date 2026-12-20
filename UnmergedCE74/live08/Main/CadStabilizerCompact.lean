import CadBlockRange
import Q473Plus.Cad.ResidueSpecialization

namespace Q473Plus.Cad.StalkAction

variable {G Γ ι : Type*} [Group G] [Group Γ] [MulAction G ι]
    [TopologicalSpace G] [CompactSpace G] [TopologicalSpace Γ]
    [TopologicalSpace ι] [T1Space ι]

theorem compact_stabilizer_of_coordinates (A : StalkAction G Γ ι)
    (ht : ‹TopologicalSpace G› = TopologicalSpace.induced A.configCoordinates inferInstance)
    (i : ι) : CompactSpace (MulAction.stabilizer G i) := by
  have hc : Continuous A.configCoordinates := by
    rw [ht]
    exact continuous_induced_dom
  have orbit : Continuous (fun g : G => g • i) := (continuous_apply i).comp hc.snd
  have closed : IsClosed (MulAction.stabilizer G i : Set G) :=
    (isClosed_singleton (x := i)).preimage orbit
  exact isCompact_iff_compactSpace.mp closed.isCompact

variable [IsTopologicalGroup Γ] [T2Space Γ]

theorem open_specialization_in_block_range {K L : Type*}
    [Field K] [Field L] [Algebra K L] (A : StalkAction G Γ ι)
    (ht : ‹TopologicalSpace G› = TopologicalSpace.induced A.configCoordinates inferInstance)
    (E : IntermediateField K L) (σ : (L ≃ₐ[K] L) →* G)
    (τ : (L ≃ₐ[E] L) →* Γ) (e : (E →ₐ[K] L) ≃ ι)
    (equivariance : ∀ g : L ≃ₐ[K] L, e (g.toAlgHom.comp E.val) = σ g • e E.val)
    (comparison : ∀ g : L ≃ₐ[E] L, A.act (σ (g.restrictScalars K)) (e E.val) = τ g)
    (closed : IsClosed (σ.range : Set G)) [σ.range.FiniteIndex] :
    IsOpen ((τ.range.comap (A.onBlock (e E.val)).range.subtype) :
      Set (A.onBlock (e E.val)).range) := by
  letI := A.compact_stabilizer_of_coordinates ht (e E.val)
  obtain ⟨_, op, _⟩ := A.open_block_in_range ht (e E.val) σ.range closed
  rw [← A.specialization_image E σ τ e equivariance comparison]
  have eq : (blockImage (MulAction.stabilizer G (e E.val)) (A.onBlock (e E.val))
      σ.range).comap (A.onBlock (e E.val)).range.subtype =
      blockImage (MulAction.stabilizer G (e E.val))
        (A.onBlock (e E.val)).rangeRestrict σ.range := by
    ext x
    constructor
    · rintro ⟨g, hg, eq⟩
      exact ⟨g, hg, Subtype.ext eq⟩
    · rintro ⟨g, hg, eq⟩
      exact ⟨g, hg, congrArg Subtype.val eq⟩
  rw [eq]
  exact op

end Q473Plus.Cad.StalkAction
