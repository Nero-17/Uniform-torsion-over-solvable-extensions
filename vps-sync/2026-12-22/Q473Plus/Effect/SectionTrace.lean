import Mathlib.LinearAlgebra.Trace
namespace Q473Plus.Effect.Payload

theorem section_trace {F M : Type} [Field F] [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] {n : ℕ} (q : (Fin n → F) →ₗ[F] M)
    (t : M →ₗ[F] (Fin n → F)) (sec : q.comp t = LinearMap.id) :
    (∑ i, t (q (Pi.single i 1)) i) = (Module.finrank F M : F) := by
  calc
    _ = LinearMap.trace F _ (t.comp q) := by
      rw [LinearMap.trace_eq_matrix_trace F (Pi.basisFun F (Fin n))]
      simp [Matrix.trace]
    _ = LinearMap.trace F M (q.comp t) := by rw [LinearMap.trace_comp_comm']
    _ = _ := by rw [sec, LinearMap.trace_id]

end Q473Plus.Effect.Payload
