import Mathlib.RingTheory.Nullstellensatz
namespace Q473Plus.Effect.Degree
open MvPolynomial
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {m n : ℕ}
    (g : Fin m → MvPolynomial (Fin n) Ω)

theorem zeroLocusProduct_mem (h : (Ideal.span (Set.range g)).IsRadical)
    (p : MvPolynomial (Fin n) Ω) :
    p ∈ Ideal.span (Set.range g) ↔
      ∀ x : Fin n → Ω, (∀ j, eval x (g j) = 0) → eval x p = 0 := by
  have eq : vanishingIdeal Ω (zeroLocus Ω (Ideal.span (Set.range g))) =
      Ideal.span (Set.range g) := vanishingIdeal_zeroLocus_eq_radical _ |>.trans h.radical
  rw [← eq,mem_vanishingIdeal_iff,zeroLocus_span]
  simp only [Set.mem_ofPred_eq,Set.forall_mem_range,aeval_eq_eval]

theorem zeroLocusProduct_nonempty :
    Ideal.span (Set.range g) ≠ ⊤ ↔ ∃ x : Fin n → Ω, ∀ j, eval x (g j) = 0 := by
  have eq : zeroLocus Ω (Ideal.span (Set.range g)) = ∅ ↔ Ideal.span (Set.range g) = ⊤ := by
    constructor
    · intro h
      rw [← Ideal.radical_eq_top,← vanishingIdeal_zeroLocus_eq_radical (K := Ω),h,
        vanishingIdeal_empty]
    · intro h
      rw [h,zeroLocus_top]
      rfl
  refine (not_congr eq.symm).trans (Set.nonempty_iff_ne_empty.symm.trans ?_)
  rw [zeroLocus_span]
  simp only [Set.Nonempty,Set.mem_ofPred_eq,Set.forall_mem_range,aeval_eq_eval]

end Q473Plus.Effect.Degree
