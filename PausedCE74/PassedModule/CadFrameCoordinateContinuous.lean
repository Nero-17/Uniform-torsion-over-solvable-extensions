import CadFrameAdjoinFinite

namespace Q473Plus.Cad

theorem frame_coordinate_continuous2970 {K Ω W ι J : Type*}
    [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [Finite J] [Finite ι] [AddCommGroup W] [Module (ZMod 3) W]
    [TopologicalSpace (W ≃ₗ[ZMod 3] W)]
    (χ : (Ω ≃ₐ[K] Ω) →* (W ≃ₗ[ZMod 3] W))
    (r : W → ι → Ω) (sep : Function.Injective r)
    (gal : ∀ σ w j, r (χ σ w) j = σ (r w j))
    (b : J → W) (detect : ∀ a : W ≃ₗ[ZMod 3] W, (∀ i, a (b i) = b i) → a = 1) :
    Continuous χ := by
  have ho := frame_adjoin_kernel_open2970 χ r sep gal b detect
  rw [continuous_def]
  intro s _
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨(fun y => x⁻¹ * y) ⁻¹' (χ.ker : Set (Ω ≃ₐ[K] Ω)), ?_,
    ho.preimage (continuous_const.mul continuous_id), ?_⟩
  · intro y hy
    change χ (x⁻¹ * y) = 1 at hy
    rw [map_mul, map_inv, inv_mul_eq_one] at hy
    change χ y ∈ s
    rw [← hy]
    exact hx
  · change x⁻¹ * x ∈ χ.ker
    rw [inv_mul_cancel]
    exact χ.ker.one_mem

end Q473Plus.Cad
