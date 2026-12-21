import CadFrameKernel25

namespace Q473Plus.Cad

theorem frame_continuous_basis2970 {G W ι : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup W] [Module (ZMod 3) W] [Finite ι]
    [TopologicalSpace (W ≃ₗ[ZMod 3] W)]
    (χ : G →* (W ≃ₗ[ZMod 3] W)) (b : Module.Basis ι (ZMod 3) W)
    (ho : ∀ i, IsOpen {σ : G | χ σ (b i) = b i}) : Continuous χ := by
  have hk : IsOpen (χ.ker : Set G) := by
    have eq : (χ.ker : Set G) = ⋂ i, {σ : G | χ σ (b i) = b i} := by
      ext σ
      rw [Set.mem_iInter, SetLike.mem_coe, MonoidHom.mem_ker]
      constructor
      · intro h i
        rw [Set.mem_setOf_eq, h]
        rfl
      · intro h
        apply LinearEquiv.toLinearMap_injective
        exact b.ext h
    rw [eq]
    exact isOpen_iInter_of_finite ho
  apply continuous_def.mpr
  intro s _
  apply isOpen_iff_forall_mem_open.mpr
  intro σ hσ
  refine ⟨(fun τ : G => σ⁻¹ * τ) ⁻¹' (χ.ker : Set G), ?_,
    hk.preimage (continuous_const.mul continuous_id), ?_⟩
  · intro τ hτ
    change χ (σ⁻¹ * τ) = 1 at hτ
    rw [map_mul, map_inv, inv_mul_eq_one] at hτ
    change χ τ ∈ s
    rw [← hτ]
    exact hσ
  · change σ⁻¹ * σ ∈ χ.ker
    rw [inv_mul_cancel]
    exact χ.ker.one_mem

theorem frame_kernel_basis2970 {K Ω W ι : Type*}
    [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [AddCommGroup W] [Module (ZMod 3) W] [Finite ι]
    (χ : (Ω ≃ₐ[K] Ω) →* (W ≃ₗ[ZMod 3] W)) (b : Module.Basis ι (ZMod 3) W)
    (ho : ∀ i, IsOpen {σ : Ω ≃ₐ[K] Ω | χ σ (b i) = b i}) :
    ∃ (L : IntermediateField K Ω) (_ : FiniteDimensional K L) (_ : IsGalois K L),
      L = IntermediateField.fixedField χ.ker ∧ L.fixingSubgroup = χ.ker ∧
      ∃ (r : (Ω ≃ₐ[K] Ω) →* (L ≃ₐ[K] L)) (ψ : (L ≃ₐ[K] L) →* (W ≃ₗ[ZMod 3] W)),
        (∀ σ (x : L), (r σ x : Ω) = σ x.val) ∧ Function.Surjective r ∧
        r.ker = χ.ker ∧ Function.Injective ψ ∧ ψ.comp r = χ ∧
        (∀ σ, ψ (r σ) = χ σ) ∧ ψ.range = χ.range := by
  letI : TopologicalSpace (W ≃ₗ[ZMod 3] W) := ⊥
  letI : DiscreteTopology (W ≃ₗ[ZMod 3] W) := ⟨rfl⟩
  exact frame_kernel_descent2970 χ (frame_continuous_basis2970 χ b ho)

end Q473Plus.Cad
