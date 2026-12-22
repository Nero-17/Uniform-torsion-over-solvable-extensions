import Q473Plus.Effect.SliceLift
import Q473Plus.Effect.SliceRadical
import Q473Plus.Effect.ChartSpan
import Q473Plus.Effect.ChartNormalQuery
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {Ω R k : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {a p r d q : ℕ}
theorem slice_chart (c : R → k) (one : R) (hc : c one = 1)
    (mon : Fin a → Formula R (Fin r)) (slot : Fin a → Fin a → Fin p) (x : Fin p → Ω)
    (L : (Fin a → Ω) ≃ₗ[Ω] ↥(homogeneousSubmodule (Fin 1 × Fin r) Ω d))
    (basis : ∀ i, MvPolynomial.rename (fun j => ((0 : Fin 1), j))
      ((mon i).poly (algebraMap k Ω ∘ c)) = (L (Pi.single i 1)).val)
    (valid : holds c (chartNormalQuery one mon slot q) x) :
    let forms := chartFormula one mon slot
    let P := coneIdeal c forms x
    ∀ (_ : ∀ n ≥ d, ∀ f ∈ P, f.IsHomogeneous n → f ∈ degreeSpan P d) (j : Fin r),
      (equations (familyCoeff c x) (normalizedEquations (.inl one)
        (fun i => (forms i).recode Formula.coeff (fun z => .var z.2)) j)).IsRadical := by
  intro forms P trunc j
  have span := chart_span c one mon slot x L basis P (firstChartCode (q := q))
    ((chartNormalQuery_spec c one mon slot q x L basis).mp valid)
  obtain ⟨unit,lift⟩ := slice_lift (familyCoeff c x) (.inl one) (by simp [familyCoeff,hc])
    forms j P span trunc
  refine slice_radical P _ j (coneIdeal_radical c forms x) unit ?_ lift
  intro u hu hj
  rw [equations,zeroLocus_span]
  simp only [Set.mem_setOf_eq,Set.forall_mem_range]
  intro i
  cases i using Fin.cases with
  | zero => simp [normalizedEquations,Formula.poly,familyCoeff,hc,hj]
  | succ i =>
    simp only [normalizedEquations,Fin.cons_succ]
    obtain ⟨n,hn⟩ := chartFormula_hom c one mon slot x L basis i
    apply (Payload.homogeneous_ratio_zero (algebraMap Ω Ω) (fun k => u (0,k)) j hj hn).mpr
    change aeval (fun k => u (0,k)) (((forms i).recode Formula.coeff
      (fun z => .var z.2)).poly (familyCoeff c x)) = 0
    rw [chart_recode_poly,aeval_rename]
    have e : (fun k => u (0,k)) ∘ (Prod.snd : Fin 1 × Fin r → Fin r) = u := by
      funext z
      obtain ⟨b,l⟩ := z
      rw [Subsingleton.elim b 0]
      rfl
    rw [e]
    exact hu _ (Ideal.le_radical (Ideal.subset_span ⟨i,rfl⟩))
end Q473Plus.Effect.Atlas.Query
