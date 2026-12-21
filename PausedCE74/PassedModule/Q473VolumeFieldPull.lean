import Q473VolumeLayerEmbedding
open AlgebraicGeometry Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
noncomputable section

variable {K W M : Type} [Field K] [Field W] [Algebra ℂ K] [Algebra ℂ W]
  [AddCommGroup M] [Module ℂ M] (L : Submodule ℂ K)
  (σ : K ≃ₐ[ℂ] W) (u : Wˣ) (read : M →ₗ[ℂ] W) (hr : Function.Injective read)
  (mem : ∀ t : L, (u : W) * σ t.val ∈ LinearMap.range read)

def volume_field_pull : L →ₗ[ℂ] M :=
  (LinearEquiv.ofInjective read hr).symm.toLinearMap.comp
    (((LinearMap.mul ℂ W (u : W)).comp (σ.toLinearMap.comp L.subtype)).codRestrict
      (LinearMap.range read) mem)

theorem volume_field_pull_read (t : L) :
    read (volume_field_pull L σ u read hr mem t) = (u : W) * σ t.val := by
  let E := LinearEquiv.ofInjective read hr
  exact congrArg Subtype.val (E.apply_symm_apply ⟨(u : W) * σ t.val, mem t⟩)

theorem volume_field_pull_injective :
    Function.Injective (volume_field_pull L σ u read hr mem) := by
  intro a b h
  have eq := congrArg read h
  rw [volume_field_pull_read, volume_field_pull_read] at eq
  exact Subtype.ext (σ.injective (mul_left_cancel₀ u.ne_zero eq))

end
end Q473Plus.Cad
