import Q473Plus.Lie.QuotientSandwich
import Q473Plus.Lie.Multiplicity
import Q473Plus.Lie.TraceSwapExtension
import Q473Plus.Lie.TraceSandwich

namespace Q473Plus.Lie.Nearby
open Matrix

theorem exact_column_nonzero_end19 {R V : Type} [Field R] [Field V] {r d : ℕ}
    (j : R →+* V) (β : Fin r → V) (w : Fin d → V)
    (f : Fin r → Fin r → Matrix (Fin d) (Fin d) R)
    (line : ∀ x, ∃ c : V, ∀ i, flat j β (act f x) i = w i * c)
    (nonzero : ∃ x i, flat j β (act f x) i ≠ 0) :
    ∃ l u, columnBlock j β f l = vecMulVec w u ∧ columnBlock j β f l ≠ 0 := by
  have h : ∀ x, along j β 0 w (act f x) := by
    intro x
    obtain ⟨c,hc⟩ := line x
    exact ⟨c,fun i => by rw [hc i, sub_self]⟩
  have somecol : ∃ l, columnBlock j β f l ≠ 0 := by
    by_contra! allzero
    obtain ⟨x,i,hi⟩ := nonzero
    apply hi
    rw [flat_act]
    simp [allzero]
  obtain ⟨l,hl⟩ := somecol
  obtain ⟨u,hu⟩ := along_columns j β 0 w f h l
  refine ⟨l,u,?_,hl⟩
  ext i a
  exact sub_eq_zero.mp (zero_dvd_iff.mp (hu i a))

#print axioms exact_column_nonzero_end19
#print axioms sandwich_of_quotient
#print axioms multiplicity_ge_two
#print axioms Q473Plus.Lie.Primes.trace_swap_extension
#print axioms Q473Plus.Effect.Swap.casimir_same
end Q473Plus.Lie.Nearby
