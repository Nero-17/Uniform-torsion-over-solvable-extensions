import TraceField05
import TraceCM05
import GeomUnits05

namespace Q473Plus.Lie.Primes
open Matrix Q473.Rank Q473.ModelBridge Q473.Variety

theorem c03_trace_factors {N L K F k : Type} [Fintype N] [DecidableEq N]
    [Field L] [Field K] [Field F] [CharZero K] [Field k]
    {A : AbelianVariety k} (noCM : NoGeometricCMFactor A)
    (iC : K →+* ℂ) (iF : K →+* F) (f : ℂ →+* L) (j : F →+* L)
    (comm : ∀ a, j (iF a) = f (iC a))
    {n : ℕ} {d : Fin n → ℕ} {g : ℕ} {gX t s degree : Fin n → ℕ}
    (w : ∀ b, FactorWitness A (gX b) (t b) (s b) (degree b))
    (le : ∀ b, gX b ≤ g)
    (ρ : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₐ[ℂ] Matrix N N ℂ)
    (total : ∑ i, ∑ a, geomUnit05 ρ i a a = 1)
    (diag : ∀ i a, (geomUnit05 ρ i a a).trace = ((t i * s i : ℕ) : ℂ))
    (sp : ∀ x ∈ ρ.range, ∃ c : (Σ i, Fin (d i) × Fin (d i)) → ℂ,
      x = ∑ z, c z • geomUnit05 ρ z.1 z.2.1 z.2.2)
    (S : Set (Matrix N N K)) (desc : ∀ x ∈ S, iC.mapMatrix x ∈ ρ.range)
    (u v : N → F)
    (hx : vecMulVec u v ∈ Submodule.span F (iF.mapMatrix '' S)) :
    vecMulVec u v = 0 := by
  exact trace_field05 iC iF f j comm (E := ρ.range) g (geomUnit05 ρ)
    (fun i => t i * s i) (trace_factor_bounds_ce74 w noCM le)
    (geomUnit05_mul ρ) (geomUnit05_orth ρ) total diag
    (fun i a b => ⟨Pi.single i (Matrix.single a b 1), rfl⟩)
    sp S desc u v hx

#print axioms c03_trace_factors
end Q473Plus.Lie.Primes
