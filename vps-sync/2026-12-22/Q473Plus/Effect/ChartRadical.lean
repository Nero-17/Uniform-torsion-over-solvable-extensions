import Q473Plus.Effect.ChartTruncationPower
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Ω : Type} [Field Ω] {r : ℕ}

theorem chart_radical (P : Ideal (MvPolynomial (Fin 1 × Fin r) Ω)) (d : ℕ)
    (proper : P ≠ ⊤) (rad : P.IsRadical)
    (hom : P.IsHomogeneous (homogeneousSubmodule (Fin 1 × Fin r) Ω))
    (trunc : ∀ n ≥ d, ∀ f ∈ P, f.IsHomogeneous n → f ∈ degreeSpan P d) :
    (degreeSpan P d).radical = P := by
  apply le_antisymm
  · have le : degreeSpan P d ≤ P := Ideal.span_le.mpr (fun _ h => h.1)
    exact (Ideal.radical_mono le).trans_eq rad.radical
  intro p hp
  rw [← sum_homogeneousComponent p]
  apply Ideal.sum_mem
  intro n _
  have hn := homogeneousComponent_mem_of_mem hom hp n
  by_cases h : n = 0
  · subst n
    rw [homogeneousComponent_zero] at hn ⊢
    by_cases hz : p.coeff 0 = 0
    · rw [hz,map_zero]; exact Ideal.zero_mem _
    have hu : IsUnit (C (p.coeff 0) : MvPolynomial (Fin 1 × Fin r) Ω) := (isUnit_iff_ne_zero.mpr hz).map C
    exact (proper (Ideal.eq_top_of_isUnit_mem _ hn hu)).elim
  · refine ⟨d+1,trunc (n * (d+1)) ?_ _ (Ideal.pow_mem_of_mem _ hn _ (by omega)) ?_⟩
    · exact (Nat.le_succ d).trans (Nat.le_mul_of_pos_left _ (by omega))
    · exact IsHomogeneous.pow (homogeneousComponent_mem n p) (d+1)

theorem chart_power_all (P : Ideal (MvPolynomial (Fin 1 × Fin r) Ω)) (d : ℕ)
    (hom : P.IsHomogeneous (homogeneousSubmodule (Fin 1 × Fin r) Ω))
    (trunc : ∀ n ≥ d, ∀ f ∈ P, f.IsHomogeneous n → f ∈ degreeSpan P d)
    (p : MvPolynomial (Fin 1 × Fin r) Ω) (hp : p ∈ P) (j : Fin 1 × Fin r) :
    X j ^ d * p ∈ degreeSpan P d := by
  rw [← sum_homogeneousComponent p,Finset.mul_sum]
  exact Ideal.sum_mem _ fun n _ => chart_truncation_power P d trunc n _
    (homogeneousComponent_mem_of_mem hom hp n) (homogeneousComponent_mem n p) j
end Q473Plus.Effect.Atlas.Query


