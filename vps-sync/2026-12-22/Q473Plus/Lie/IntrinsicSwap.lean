import Q473Plus.Lie.TracePolynomial
import Q473Plus.Lie.MatrixFibres
import Q473Plus.Lie.BlockTrace

namespace Q473Plus.Effect.Swap
open Q473Plus.Lie.Primes Q473.Rank Matrix

theorem intrinsic_swap {N I : Type} [Fintype N] [DecidableEq N] [Fintype I]
    {E : Subalgebra ℂ (Matrix N N ℂ)} {e dual : I → Matrix N N ℂ}
    (h : TraceBases E e dual) (exclude : ∀ X ∈ E, ¬hasRankOne X) :
    swapPoly (casimir e dual) (Fintype.card N) = 0 := by
  obtain ⟨n,d,_,⟨φ⟩⟩ := trace_split h
  apply annihilate_sum _ (fun i a => fibreUnit φ i a a) (fibreUnit_sum φ)
  intro i j a b
  by_cases hij : i = j
  · subst j
    let A := fibreUnit φ i a a
    let B := fibreUnit φ i b b
    let X := fibreUnit φ i a b
    let Y := fibreUnit φ i b a
    have hA := fibreUnit_mem φ i a a
    have hB := fibreUnit_mem φ i b b
    obtain ⟨m,hm,hn,ht⟩ := block_trace A (fibreUnit_mul φ i a a a)
      (fibreUnit_ne_zero φ i a a) (exclude _ hA)
    have ht' : B.trace = (m : ℂ) := by
      rw [← ht, show B = Y * X from (fibreUnit_mul φ i b a b).symm, trace_mul_comm]
      rw [show X * Y = A from fibreUnit_mul φ i a b a]
    have hne : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    refine annihilate_same _ A B X Y m _ hm hn (fibreUnit_mul φ i b b a)
      (fibreUnit_mul φ i a a b) (fibreUnit_mul φ i a b a) (fibreUnit_mul φ i b a b) ?_ ?_
    · rw [← ht]
      exact casimir_same h A B X Y hA (fibreUnit_mem φ i b a) (fibreUnit_mul φ i b b a)
        (fibreUnit_mul φ i b a a) (fibreUnit_mul φ i a b a) (ht ▸ hne)
        (fibreUnit_same φ i a b)
    · rw [← ht']
      exact casimir_same h B A Y X hB (fibreUnit_mem φ i a b) (fibreUnit_mul φ i a a b)
        (fibreUnit_mul φ i a b b) (fibreUnit_mul φ i b a b) (ht' ▸ hne)
        (fibreUnit_same φ i b a)
  · exact annihilate_right _ _ _ (.inl (casimir_off h _ _ (fibreUnit_mem φ i a a)
      (fibreUnit_off φ i j hij a b)))

end Q473Plus.Effect.Swap
