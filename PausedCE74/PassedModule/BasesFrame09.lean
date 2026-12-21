import TraceCompose
import BettiTraceBases08
import GeomDiag06

namespace Q473Plus.Lie.Primes
open Matrix Q473.Rank

theorem basesFrame09 {L : Type} [Field L] (f : ℂ →+* L) (g : ℕ) {n : ℕ} {d : Fin n → ℕ} {N : Type} [Fintype N] [DecidableEq N]
    (ρ : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₐ[ℂ] Matrix N N ℂ)
    (m : Fin n → ℕ) (hm : ∀ i, 2 ≤ m i ∧ m i ≤ 2*g)
    (P : Matrix N (Σ i, Fin (m i) × Fin (d i)) ℂ)
    (Q : Matrix (Σ i, Fin (m i) × Fin (d i)) N ℂ)
    (hPQ : P * Q = 1)
    (act : ∀ (x : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
      (j : Fin n) (r : Fin (m j)) (k : Fin (d j)),
      (Q * ρ x * P) ⟨j,r,k⟩ ⟨j,r,k⟩ = x j k k) :
    (∀ i a, (geomUnit05 ρ i a a).trace = (m i : ℂ)) ∧
    (∀ x ∈ ρ.range, ∃ c : (Σ i, Fin (d i) × Fin (d i)) → ℂ,
      x = ∑ t, c t • geomUnit05 ρ t.1 t.2.1 t.2.2) ∧
    (∑ i, d i * m i) = Fintype.card N ∧
    ∀ x : Matrix N N L, x ∈ Submodule.span L
      (f.mapMatrix '' (ρ.range : Set (Matrix N N ℂ))) → ¬ hasRankOne x := by
  have diag (i : Fin n) (a : Fin (d i)) :
      (geomUnit05 ρ i a a).trace = (m i : ℂ) := by
    simpa using geomDiag06 ρ m P Q hPQ act i a a
  have total := geomSpan06_one ρ
  have tr := congrArg Matrix.trace total
  simp only [Matrix.trace_sum, diag, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Matrix.trace_one] at tr
  have count : (∑ i, d i * m i) = Fintype.card N := by exact_mod_cast tr
  have hb := bettiTraceBases08 ρ m (fun i => lt_of_lt_of_le (by decide : 0 < 2) (hm i).1)
    P Q hPQ act
  exact ⟨diag, geomSpan06_range ρ, count,
    trace_from_orthogonal_units_ce74 f g (geomUnit05 ρ) m hm (geomUnit05_mul ρ)
      (geomUnit05_orth ρ) total hb⟩

end Q473Plus.Lie.Primes
