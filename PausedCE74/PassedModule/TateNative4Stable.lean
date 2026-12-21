import TateNative7

namespace Q473Plus.Effect.RankTables
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (L : IntermediateField K Ω) (H : Subgroup (Ω ≃ₐ[K] Ω)) [normal : H.Normal]
    (fixed : ∀ x : Ω, x ∈ L ↔ ∀ h ∈ H, h x = x)

include fixed normal in
theorem fixedStableNative4 :
    ∀ (σ : Ω ≃ₐ[K] Ω) (x : Ω), x ∈ L → σ x ∈ L := by
  intro σ x hx
  apply (fixed (σ x)).mpr
  intro h hh
  have hc : σ⁻¹ * h * σ ∈ H := by
    simpa only [inv_inv] using (inferInstance : H.Normal).conj_mem h hh σ⁻¹
  have he := (fixed x).mp hx _ hc
  change σ.symm (h (σ x)) = x at he
  exact (σ.apply_symm_apply _).symm.trans (congrArg σ he)

theorem fixed_le_kerNative4 :
    H ≤ (restrictNative7 L (fixedStableNative4 L H fixed)).ker := by
  intro σ hσ
  apply (mem_ker_restrictNative7_iff L _ σ).mpr
  intro x hx
  exact (fixed x).mp hx σ hσ

end Q473Plus.Effect.RankTables

