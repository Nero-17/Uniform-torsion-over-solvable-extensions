import Q473Plus.Effect.BasisGram
import Q473.ModelBridge.Coordinates

namespace Q473Plus.Effect.RankTables
open Q473.ModelBridge Matrix

theorem integral_betti_trace {R S H : Type} [Ring R] [Algebra ℚ R] [Ring S]
    [AddCommGroup H] {n : ℕ} {L : Subring R}
    (e : S ≃+* L) (f : R →ₐ[ℚ] Matrix (Fin n) (Fin n) ℝ)
    (ρ : S →+* Module.End ℤ H) (b : H ≃ₗ[ℤ] (Fin n → ℤ))
    (P : (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (intertwine : ∀ x : S, P.val * (Int.castRingHom ℝ).mapMatrix (matrixAction ρ b x) =
      f (e x).val * P.val) :
    ∃ tr : L →+ ℤ, ∀ x : L, (f x.val).trace = (tr x : ℝ) := by
  let A := (matrixAction ρ b).comp e.symm.toAddMonoidHom
  refine ⟨{ toFun := fun x => (A x).trace
            map_zero' := by simp
            map_add' := by intros; simp }, ?_⟩
  intro x
  obtain ⟨s,rfl⟩ := e.surjective x
  have h := Swap.trace_conjugate P.val (↑P⁻¹) P.inv_val P.val_inv
    ((Int.castRingHom ℝ).mapMatrix (matrixAction ρ b s)) 1 (f (e s).val) 1
    (intertwine s) (by simp)
  rw [Matrix.mul_one,Matrix.mul_one] at h
  rw [← h]
  change _ = ((A (e s)).trace : ℝ)
  simp [A,Matrix.trace,Matrix.diag]

end Q473Plus.Effect.RankTables
