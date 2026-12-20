import SearchEmbedding

namespace Q473Plus.Effect.FiniteProof
open Polynomial

theorem absoluteEmbedding_complete (i j : ℕ)
    {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    (eK : AdjoinRoot (absoluteRational i) ≃ₐ[ℚ] K)
    (eL : AdjoinRoot (absoluteRational j) ≃ₐ[ℚ] L)
    (σ : K →ₐ[ℚ] L) :
    ∃ y : AdjoinRoot (absoluteRational j),
      aeval y (absoluteRational i) = 0 ∧
      (∃! f : AdjoinRoot (absoluteRational i) →ₐ[ℚ] AdjoinRoot (absoluteRational j),
        f (AdjoinRoot.root (absoluteRational i)) = y) ∧
      ∀ f : AdjoinRoot (absoluteRational i) →ₐ[ℚ] AdjoinRoot (absoluteRational j),
        f (AdjoinRoot.root (absoluteRational i)) = y →
        ∀ x, eL (f x) = σ (eK x) := by
  let g := eL.symm.toAlgHom.comp (σ.comp eK.toAlgHom)
  have h : aeval (g (AdjoinRoot.root (absoluteRational i))) (absoluteRational i) = 0 := by
    rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have hu := (absoluteEmbedding_iff i _).mp h
  refine ⟨_, h, hu, ?_⟩
  intro f hf x
  have heq : f = g := hu.unique hf rfl
  rw [heq]
  exact eL.apply_symm_apply (σ (eK x))

#print axioms absoluteEmbedding_complete
end Q473Plus.Effect.FiniteProof
