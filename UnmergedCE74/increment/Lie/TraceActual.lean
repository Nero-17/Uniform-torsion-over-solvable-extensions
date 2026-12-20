import Q473Plus.Lie.TracePolynomial
import Q473Plus.Lie.TraceSwapExtension
import Q473Plus.Lie.GeometricTrace
namespace Q473Plus.Lie.Primes
open Q473Plus.Effect.Swap Q473.Rank Matrix

theorem trace_swap_from_single_exchange_ce74 {N I L : Type} [Fintype N] [DecidableEq N]
    [Fintype I] [Field L] (f : ℂ →+* L)
    {E : Subalgebra ℂ (Matrix N N ℂ)} {e dual : I → Matrix N N ℂ}
    (hb : TraceBases E e dual) (S : Matrix (N × N) (N × N) ℂ)
    (hs : ∀ i j a b, S (i,j) (a,b) = ∑ t, e t i a * dual t j b)
    (g : ℕ) {n : ℕ} {d : Fin n → ℕ}
    (A : ∀ i, Fin (d i) → Matrix N N ℂ)
    (total : ∑ i, ∑ a, A i a = 1)
    (pairs : ∀ i j a b, let W := pairMatrix (A i a) (A j b)
      S * W = 0 ∨ ∃ m : ℕ, 2 ≤ m ∧ m ≤ 2*g ∧
      ∃ U : Matrix (N × N) (N × N) ℂ, S * W = (m : ℂ)⁻¹ • U ∧ S * U = (m : ℂ)⁻¹ • W)
    (x : Matrix N N L) (hx : x ∈ Submodule.span L (f.mapMatrix '' (E : Set (Matrix N N ℂ)))) :
    ¬ hasRankOne x := by
  refine trace_swap_extension f hb S hs g ?_ ?_ x hx
  · refine annihilate_sum _ A total ?_
    intro i j a b
    apply annihilate_right
    rcases pairs i j a b with hz | ⟨m, hlo, hhi, U, hU, hW⟩
    · exact Or.inl hz
    · refine Or.inr ⟨m, hlo, hhi, ?_⟩
      rw [hU, Matrix.mul_smul, hW, smul_smul]
  · apply Finset.prod_ne_zero_iff.mpr
    intro m hm
    have low := (Finset.mem_Icc.mp hm).1
    have h : m ^ 2 ≠ 1 := by nlinarith
    exact sub_ne_zero.mpr (by exact_mod_cast h)

#print axioms trace_swap_from_single_exchange_ce74


end Q473Plus.Lie.Primes

