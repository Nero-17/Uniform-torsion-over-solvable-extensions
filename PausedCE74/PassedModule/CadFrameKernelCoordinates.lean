import CadFrameAdjoinKernel
import CadFrameKernel25

namespace Q473Plus.Cad

theorem frame_kernel_coordinates2970 {K Ω W ι J : Type}
    [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [AddCommGroup W] [Module (ZMod 3) W]
    [TopologicalSpace (W ≃ₗ[ZMod 3] W)] [DiscreteTopology (W ≃ₗ[ZMod 3] W)]
    (χ : (Ω ≃ₐ[K] Ω) →* (W ≃ₗ[ZMod 3] W)) (cont : Continuous χ)
    (r : W → ι → Ω) (sep : Function.Injective r)
    (gal : ∀ σ w j, r (χ σ w) j = σ (r w j))
    (b : Module.Basis J (ZMod 3) W) :
    ∃ (L : IntermediateField K Ω) (_ : FiniteDimensional K L) (_ : IsGalois K L),
      L = IntermediateField.fixedField χ.ker ∧ L.fixingSubgroup = χ.ker ∧
      L = IntermediateField.adjoin K (Set.range (fun p : W × ι => r p.1 p.2)) ∧
      L = IntermediateField.adjoin K (Set.range (fun p : J × ι => r (b p.1) p.2)) ∧
      ∃ (res : (Ω ≃ₐ[K] Ω) →* (L ≃ₐ[K] L)) (ψ : (L ≃ₐ[K] L) →* (W ≃ₗ[ZMod 3] W)),
        (∀ σ (x : L), (res σ x : Ω) = σ x.val) ∧ Function.Surjective res ∧
        res.ker = χ.ker ∧ Function.Injective ψ ∧ ψ.comp res = χ ∧
        (∀ σ, ψ (res σ) = χ σ) ∧ ψ.range = χ.range := by
  obtain ⟨L, fd, hg, hL, hker, descent⟩ := frame_kernel_descent2970 χ cont
  have hall := frame_adjoin_kernel2970 χ r sep gal (fun w => w)
    (fun a ha => LinearEquiv.ext ha)
  have heq : L = IntermediateField.adjoin K (Set.range (fun p : W × ι => r p.1 p.2)) := by
    rw [hL, ← hall]
    exact InfiniteGalois.fixedField_fixingSubgroup _
  exact ⟨L, fd, hg, hL, hker, heq, heq.trans (frame_basis_adjoin_eq2970 χ r sep gal b).symm,
    descent⟩

end Q473Plus.Cad
