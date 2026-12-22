import Q473Plus.Effect.TensorBlockCoordinates

namespace Q473Plus.Effect.Degree

theorem chart_tensor_section {k K I : Type} [Field k] [Field K] [Algebra k K]
    [Fintype I] (A : Subring K) {r : ℕ} (n m : I → ℕ)
    (b : Module.Basis (Fin r) K (KaehlerDifferential k K))
    (w : differentialBlocks k K n m) (h : ∀ p, (blockBasis n m b).coord p w ∈ A)
    {S : Type} [AddCommMonoid S] [Module A S] (g : S →ₗ[A] differentialBlocks k K n m)
    (hg : ∀ p, ∃ s, g s = blockBasis n m b p) : ∃ s, g s = w := by
  classical
  choose s hs using hg
  refine ⟨∑ p, (⟨_,h p⟩ : A) • s p, ?_⟩
  simp only [map_sum, map_smul, hs]
  exact (blockBasis n m b).sum_repr w

end Q473Plus.Effect.Degree
