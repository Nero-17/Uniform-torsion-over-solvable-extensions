import Q473Plus.Lie.TracePolynomial
import Q473Plus.Lie.TraceSwapExtension
import Q473Plus.Lie.GeometricTrace
namespace Q473Plus.Lie.Primes
open Q473Plus.Effect.Swap Q473.Rank Matrix

theorem trace_swap_from_pairs_end19 {N I L : Type} [Fintype N] [DecidableEq N]
    [Fintype I] [Field L] (f : ℂ →+* L)
    {E : Subalgebra ℂ (Matrix N N ℂ)} {e dual : I → Matrix N N ℂ}
    (hb : TraceBases E e dual) (S : Matrix (N × N) (N × N) ℂ)
    (hs : ∀ i j a b, S (i,j) (a,b) = ∑ t, e t i a * dual t j b)
    (g : ℕ) {n : ℕ} {d : Fin n → ℕ}
    (A : ∀ i, Fin (d i) → Matrix N N ℂ)
    (total : ∑ i, ∑ a, A i a = 1)
    (pairs : ∀ i j a b, let W := pairMatrix (A i a) (A j b)
      S * W = 0 ∨ ∃ m : ℕ, 2 ≤ m ∧ m ≤ 2*g ∧
      S * (S * W) = ((m : ℂ)⁻¹ * (m : ℂ)⁻¹) • W)
    (x : Matrix N N L) (hx : x ∈ Submodule.span L (f.mapMatrix '' (E : Set (Matrix N N ℂ)))) :
    ¬ hasRankOne x := by
  refine trace_swap_extension f hb S hs g ?_ ?_ x hx
  · exact annihilate_sum _ A total (fun i j a b => annihilate_right S _ _ (pairs i j a b))
  · apply Finset.prod_ne_zero_iff.mpr
    intro m hm
    have low := (Finset.mem_Icc.mp hm).1
    have h : m ^ 2 ≠ 1 := by nlinarith
    exact sub_ne_zero.mpr (by exact_mod_cast h)

#print axioms trace_swap_from_pairs_end19
#print axioms traceModel_of_split_gram
#print axioms Q473Plus.Effect.Swap.geometric_member_support
end Q473Plus.Lie.Primes
