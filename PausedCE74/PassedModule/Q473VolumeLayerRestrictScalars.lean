import Q473VolumeParameterLayerIso

namespace Q473Plus.Cad
open Module

theorem volume_layer_restrict_scalars {K R L : Type*}
    [Field K] [CommRing R] [IsDomain R] [Algebra K R] [Field L] [Algebra K L]
    (w : R) (hw : w ≠ 0) (j : ℕ)
    (res : (R ⧸ Ideal.span ({w} : Set R)) ≃ₗ[K] L) :
    finrank K (↥(Ideal.span ({w ^ j} : Set R)) ⧸
      Submodule.comap (Ideal.span ({w ^ j} : Set R)).subtype
        (Ideal.span ({w ^ (j+1)} : Set R))) = finrank K L := by
  obtain ⟨E⟩ := volume_parameter_layer_iso w hw j
  exact ((E.restrictScalars K).symm.trans res).finrank_eq

/-- Restrict scalars on the associated graded pieces only.
    No lift of the residue field to the local ring is required. -/
theorem volume_graded_residue_degree {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (b : ℕ)
    (V : Fin b → Type*) [∀ j, AddCommGroup (V j)] [∀ j, Module L (V j)]
    [∀ j, Module K (V j)] [∀ j, IsScalarTower K L (V j)]
    (res : ∀ j, V j ≃ₗ[L] L) :
    finrank K (∀ j, V j) = b * finrank K L := by
  have E : (∀ j, V j) ≃ₗ[L] (Fin b → L) := LinearEquiv.piCongrRight res
  rw [(E.restrictScalars K).finrank_eq]
  simp [Module.finrank_pi_fintype]

end Q473Plus.Cad