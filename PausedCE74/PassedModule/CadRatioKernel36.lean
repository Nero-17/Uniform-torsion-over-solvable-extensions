import CadProjectiveRatios
import CadFrameKernel25

namespace Q473Plus.Cad

theorem ratio_kernel36 {K Ω W J : Type} [Field K] [Field Ω] [Algebra K Ω]
    [IsGalois K Ω] [AddCommGroup W] [Module (ZMod 3) W]
    [TopologicalSpace (W ≃ₗ[ZMod 3] W)] [DiscreteTopology (W ≃ₗ[ZMod 3] W)]
    (χ : (Ω ≃ₐ[K] Ω) →* (W ≃ₗ[ZMod 3] W)) (cont : Continuous χ)
    (v : W → J → Ω) (nonzero : ∀ w, ∃ j, v w j ≠ 0)
    (sep : ∀ w w', ∀ a : Ω, a ≠ 0 → (∀ i, v w i = a * v w' i) → w = w')
    (act : ∀ σ w, ∃ a : Ω, a ≠ 0 ∧ ∀ i, v (χ σ w) i = a * σ (v w i)) :
    ∃ (L : IntermediateField K Ω) (_ : FiniteDimensional K L) (_ : IsGalois K L),
      L.fixingSubgroup = χ.ker ∧
      (∀ w i j, v w i / v w j ∈ L) ∧
      (∀ σ : Ω ≃ₐ[K] Ω, σ ∈ L.fixingSubgroup ↔
        ∀ w i j, σ (v w i / v w j) = v w i / v w j) ∧
      ∃ ψ : (L ≃ₐ[K] L) →* (W ≃ₗ[ZMod 3] W), Function.Injective ψ ∧ ψ.range = χ.range := by
  obtain ⟨inj,eq⟩ := projective_ratios2970 (fun σ w => χ σ w) v nonzero sep act
  obtain ⟨L,fd,gal,fix,corr,r,ψ,_,_,_,faithful,_,_,im⟩ := frame_kernel_descent2970 χ cont
  refine ⟨L,fd,gal,corr,?_,?_,ψ,faithful,im⟩
  · intro w i j
    rw [fix]
    intro σ
    have h : χ σ.val = 1 := σ.property
    change σ.val (v w i / v w j) = v w i / v w j
    rw [← eq σ.val w i j,h]
    rfl
  · intro σ
    rw [corr,MonoidHom.mem_ker]
    constructor
    · intro h w i j
      rw [← eq σ w i j,h]
      rfl
    · intro h
      apply LinearEquiv.ext
      intro w
      change χ σ w = w
      apply inj
      funext ij
      exact (eq σ w ij.1 ij.2).trans (h w ij.1 ij.2)

end Q473Plus.Cad
