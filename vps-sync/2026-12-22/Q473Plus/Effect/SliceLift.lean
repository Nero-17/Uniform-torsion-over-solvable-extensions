import Q473Plus.Effect.ChartTruncationPower
import Q473Plus.Effect.ChartFormulaHom
import Q473Plus.Effect.HyperplaneQuery
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {Ω R : Type} [Field Ω] {l r d : ℕ}

theorem slice_lift (c : R → Ω) (one : R) (hc : c one = 1)
    (a : Fin l → Formula R (Fin 1 × Fin r)) (j : Fin r)
    (P : Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    (span : Ideal.span (Set.range fun i => (a i).poly c) = degreeSpan P d)
    (trunc : ∀ n ≥ d, ∀ f ∈ P, f.IsHomogeneous n → f ∈ degreeSpan P d) :
    let J := equations c (normalizedEquations one (fun i => (a i).recode Formula.coeff
      (fun z => .var z.2)) j)
    Ideal.Quotient.mk J (X j) = 1 ∧ ∀ n (f : MvPolynomial (Fin 1 × Fin r) Ω),
      f ∈ P → f.IsHomogeneous n → MvPolynomial.rename Prod.snd f ∈ J := by
  intro J
  have unit : Ideal.Quotient.mk J (X j) = 1 := by
    rw [← sub_eq_zero,← map_one (Ideal.Quotient.mk J),← map_sub,Ideal.Quotient.eq_zero_iff_mem]
    apply Ideal.subset_span
    exact ⟨0,by simp [normalizedEquations,Formula.poly,hc]⟩
  refine ⟨unit,?_⟩
  have inc : degreeSpan P d ≤ Ideal.comap (MvPolynomial.rename Prod.snd).toRingHom J := by
    rw [← span,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    change MvPolynomial.rename Prod.snd ((a i).poly c) ∈ J
    apply Ideal.subset_span
    exact ⟨i.succ,by simp [normalizedEquations,chart_recode_poly]⟩
  intro n f hf hom
  have h := inc (chart_truncation_power P d trunc n f hf hom (0,j))
  change MvPolynomial.rename Prod.snd (X (0,j) ^ d * f) ∈ J at h
  rw [map_mul,map_pow,rename_X,← Ideal.Quotient.eq_zero_iff_mem,map_mul,map_pow] at h
  simp only [unit,one_pow,one_mul] at h
  exact Ideal.Quotient.eq_zero_iff_mem.mp h
end Q473Plus.Effect.Atlas.Query
