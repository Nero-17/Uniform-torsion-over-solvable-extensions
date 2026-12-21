import Mathlib

namespace Q473Plus.Cad

/-- Transport the generic basis through the common function field, level by level. -/
theorem volume_same_level_basis {K : Type} [Field K]
    {Y V U : ℕ → Type} [∀ n, Field (Y n)] [∀ n, Field (V n)] [∀ n, Field (U n)]
    [∀ n, Algebra K (Y n)] [∀ n, Algebra K (V n)] [∀ n, Algebra K (U n)]
    (resolution : ∀ n, Y n ≃ₐ[K] V n)
    (normalization : ∀ n, V n ≃ₐ[K] U n)
    {D : ℕ → Type} (basis : ∀ n, Module.Basis (D n) K (U n)) :
    ∃ b : ∀ n, D n → Y n, (∀ n, LinearIndependent K (b n)) ∧
      ∀ n i, normalization n (resolution n (b n i)) = basis n i := by
  let e (n : ℕ) := (resolution n).trans (normalization n)
  refine ⟨fun n => (basis n).map (e n).symm.toLinearEquiv,
    fun n => ((basis n).map (e n).symm.toLinearEquiv).linearIndependent, ?_⟩
  intro n i
  change e n (((basis n).map (e n).symm.toLinearEquiv) i) = _
  rw [Module.Basis.map_apply]
  exact (e n).apply_symm_apply _

end Q473Plus.Cad
