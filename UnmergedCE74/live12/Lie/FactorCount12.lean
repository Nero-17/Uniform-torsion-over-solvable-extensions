import TraceFactor06
import GeomDiag06
import GeomSpan06

namespace Q473Plus.Lie.Primes
open Q473.ModelBridge Q473.Variety Matrix

theorem factor_count_outer12 {K N L : Type} [Field K] [Fintype N] [DecidableEq N]
    [Field L] (f : ℂ →+* L) {A : AbelianVariety K} (h : NoGeometricCMFactor A)
    {n : ℕ} {d gX t s deg : Fin n → ℕ}
    (w : ∀ i, FactorWitness A (gX i) (t i) (s i) (deg i))
    (positive : ∀ i, ∃ X : Matrix (Fin (d i)) (Fin (d i)) ℂ, X ≠ 0)
    (ρ : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₐ[ℂ] Matrix N N ℂ)
    (m : Fin n → ℕ) (copies : ∀ i, Fin (m i) ≃ Fin (t i) × Fin (s i))
    (P : Matrix N (Σ i, Fin (m i) × Fin (d i)) ℂ)
    (Q : Matrix (Σ i, Fin (m i) × Fin (d i)) N ℂ)
    (hPQ : P * Q = 1)
    (act : ∀ (x : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
      (j : Fin n) (r : Fin (m j)) (k : Fin (d j)),
      (Q * ρ x * P) ⟨j,r,k⟩ ⟨j,r,k⟩ = x j k k)
    (u v : N → L)
    (hx : vecMulVec u v ∈ Submodule.span L
      (f.mapMatrix '' (ρ.range : Set (Matrix N N ℂ)))) :
    vecMulVec u v = 0 := by
  have hd (i : Fin n) : 0 < d i := by
    obtain ⟨X,hX⟩ := positive i
    by_contra hn
    apply hX
    ext a b
    exact False.elim (hn (Nat.zero_lt_of_lt a.isLt))
  have card (i : Fin n) : m i = t i * s i := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr (copies i)
  refine trace_factor_outer_ce74 f h w hd (geomUnit05 ρ) (geomUnit05_mul ρ)
    (geomUnit05_orth ρ) (geomSpan06_one ρ) ?_ ?_ (geomSpan06_range ρ) u v hx
  · intro i a
    rw [geomDiag06 ρ m P Q hPQ act i a a, if_pos rfl, card i]
  · intro i a b
    exact ⟨Pi.single i (Matrix.single a b (1 : ℂ)), rfl⟩

#print axioms factor_count_outer12
end Q473Plus.Lie.Primes
