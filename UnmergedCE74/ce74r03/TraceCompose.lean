import TraceActual
import TraceBlock
import TraceCross
namespace Q473Plus.Lie.Primes
open Q473Plus.Effect.Swap Q473.Rank Matrix

theorem trace_from_orthogonal_units_ce74 {N L : Type} [Fintype N] [DecidableEq N]
    [Field L] (f : ℂ →+* L) {E : Subalgebra ℂ (Matrix N N ℂ)}
    {n : ℕ} {d : Fin n → ℕ} (g : ℕ)
    (e : ∀ i, Fin (d i) → Fin (d i) → Matrix N N ℂ) (m : Fin n → ℕ)
    (hm : ∀ i, 2 ≤ m i ∧ m i ≤ 2*g)
    (mul : ∀ i a b c k, e i a b * e i c k = if b = c then e i a k else 0)
    (orth : ∀ i j, i ≠ j → ∀ a b c k, e i a b * e j c k = 0)
    (total : ∑ i, ∑ a, e i a a = 1)
    (hb : TraceBases E
      (fun t : Σ i, Fin (d i) × Fin (d i) => e t.1 t.2.1 t.2.2)
      (fun t => (m t.1 : ℂ)⁻¹ • e t.1 t.2.2 t.2.1))
    (x : Matrix N N L) (hx : x ∈ Submodule.span L (f.mapMatrix '' (E : Set (Matrix N N ℂ)))) :
    ¬ hasRankOne x := by
  refine trace_swap_from_single_exchange_ce74 f hb
    (∑ i, ∑ a, ∑ b, pairMatrix (e i a b) ((m i : ℂ)⁻¹ • e i b a))
    ?_ g (fun i a => e i a a) total ?_ x hx
  · intro i j a b
    simp only [Matrix.sum_apply, pairMatrix, Matrix.of_apply, Fintype.sum_sigma,
      Fintype.sum_prod_type]
  · intro i j a b
    by_cases hij : i = j
    · subst j
      refine Or.inr ⟨m i, (hm i).1, (hm i).2, pairMatrix (e i b a) (e i a b), ?_, ?_⟩
      · exact (trace_same_restrict_ce74 e m orth i a a b b).trans
          (trace_block_exchange_ce74 (e i) (mul i) (m i) a b a b)
      · exact (trace_same_restrict_ce74 e m orth i b a a b).trans
          (trace_block_exchange_ce74 (e i) (mul i) (m i) b a a b)
    · exact Or.inl (trace_cross_zero_ce74 e m orth i j hij a a b b)

#print axioms trace_from_orthogonal_units_ce74
end Q473Plus.Lie.Primes
