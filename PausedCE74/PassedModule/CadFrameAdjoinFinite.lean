import CadFrameAdjoinKernel

namespace Q473Plus.Cad

variable {K Ω J : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

theorem frame_coords_adjoin_finite2970 [Finite J] (c : J → Ω) :
    FiniteDimensional K (IntermediateField.adjoin K (Set.range c)) ∧
    IsOpen ((IntermediateField.adjoin K (Set.range c)).fixingSubgroup :
      Set (Ω ≃ₐ[K] Ω)) := by
  have ho : ∀ j, IsOpen ((IntermediateField.adjoin K ({c j} : Set Ω)).fixingSubgroup :
      Set (Ω ≃ₐ[K] Ω)) := by
    intro j
    apply (InfiniteGalois.isOpen_iff_finite _).mpr
    haveI : Algebra.IsIntegral K Ω := Algebra.IsAlgebraic.isIntegral
    have hc : IsIntegral K (c j) := Algebra.IsIntegral.isIntegral (c j)
    exact IntermediateField.adjoin.finiteDimensional hc
  have eq : ((IntermediateField.adjoin K (Set.range c)).fixingSubgroup :
      Set (Ω ≃ₐ[K] Ω)) =
      ⋂ j, ((IntermediateField.adjoin K ({c j} : Set Ω)).fixingSubgroup :
        Set (Ω ≃ₐ[K] Ω)) := by
    ext σ
    simp only [SetLike.mem_coe, Set.mem_iInter, frame_adjoin_fixed_iff2970,
      Set.forall_mem_range, Set.mem_singleton_iff, forall_eq]
  have h := isOpen_iInter_of_finite ho
  rw [← eq] at h
  exact ⟨(InfiniteGalois.isOpen_iff_finite _).mp h, h⟩

theorem frame_ratios_adjoin_finite2970 {ι : Type*} [Finite ι] [Finite J]
    (x : ι → J → Ω) :
    let c : ι × J × J → Ω := fun p => x p.1 p.2.1 / x p.1 p.2.2
    FiniteDimensional K (IntermediateField.adjoin K (Set.range c)) ∧
    IsOpen ((IntermediateField.adjoin K (Set.range c)).fixingSubgroup :
      Set (Ω ≃ₐ[K] Ω)) :=
  frame_coords_adjoin_finite2970 (K := K)
    (fun p : ι × J × J => x p.1 p.2.1 / x p.1 p.2.2)

theorem frame_adjoin_kernel_open2970 {W ι : Type*} [Finite J] [Finite ι]
    [AddCommGroup W] [Module (ZMod 3) W]
    (χ : (Ω ≃ₐ[K] Ω) →* (W ≃ₗ[ZMod 3] W))
    (r : W → ι → Ω) (sep : Function.Injective r)
    (gal : ∀ σ w j, r (χ σ w) j = σ (r w j))
    (b : J → W) (detect : ∀ a : W ≃ₗ[ZMod 3] W, (∀ i, a (b i) = b i) → a = 1) :
    IsOpen (χ.ker : Set (Ω ≃ₐ[K] Ω)) := by
  rw [← frame_adjoin_kernel2970 χ r sep gal b detect]
  exact (frame_coords_adjoin_finite2970 (K := K)
    (fun p : J × ι => r (b p.1) p.2)).2

end Q473Plus.Cad
