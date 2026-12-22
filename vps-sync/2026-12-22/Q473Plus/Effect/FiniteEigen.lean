import Mathlib
namespace Q473Plus.Effect.Payload
theorem finite_eigen {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : Module.End K V) :
    {c : K | ∃ v : V, v ≠ 0 ∧ T v = c • v}.Finite := by
  apply T.finite_hasEigenvalue.subset
  rintro c ⟨v,hv,he⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr he,hv⟩)
end Q473Plus.Effect.Payload
