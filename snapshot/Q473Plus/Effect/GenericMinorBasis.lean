import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
namespace Q473Plus.Effect.Payload
open Module

theorem generic_minor_basis {F M : Type} [Field F] [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] {m : ℕ} (dim : finrank F M = m)
    (v : Fin m → M) (t : M →ₗ[F] (Fin m → F))
    (h : (Matrix.of fun i j => t (v j) i).det ≠ 0) :
    ∃ b : Basis (Fin m) F M, ∀ i, b i = v i := by
  have li : LinearIndependent F (t ∘ v) := Matrix.linearIndependent_cols_of_det_ne_zero h
  have hv : LinearIndependent F v := LinearIndependent.of_comp t li
  have card : Fintype.card (Fin m) = finrank F M := by simp [dim]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' v hv card, fun i => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

end Q473Plus.Effect.Payload
