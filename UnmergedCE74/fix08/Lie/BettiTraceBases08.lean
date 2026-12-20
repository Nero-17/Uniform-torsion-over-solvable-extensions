import GeomSpan06
import GeomDiag06

namespace Q473Plus.Lie.Primes
open Matrix

theorem bettiTraceBases08 {n : ℕ} {d : Fin n → ℕ} {N : Type} [Fintype N] [DecidableEq N]
    (ρ : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₐ[ℂ] Matrix N N ℂ)
    (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (P : Matrix N (Σ i, Fin (m i) × Fin (d i)) ℂ)
    (Q : Matrix (Σ i, Fin (m i) × Fin (d i)) N ℂ)
    (hPQ : P * Q = 1)
    (act : ∀ (x : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
      (j : Fin n) (r : Fin (m j)) (k : Fin (d j)),
      (Q * ρ x * P) ⟨j,r,k⟩ ⟨j,r,k⟩ = x j k k) :
    TraceBases ρ.range
      (fun t : Σ i, Fin (d i) × Fin (d i) => geomUnit05 ρ t.1 t.2.1 t.2.2)
      (fun t => (m t.1 : ℂ)⁻¹ • geomUnit05 ρ t.1 t.2.2 t.2.1) := by
  apply geomSpan06_bases ρ m hm
  intro i a
  simpa using geomDiag06 ρ m P Q hPQ act i a a

end Q473Plus.Lie.Primes
