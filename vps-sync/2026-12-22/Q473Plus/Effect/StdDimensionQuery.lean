import Q473Plus.Effect.StdDimensionCriterion
import Q473Plus.Effect.ChartNormalQuery
import Q473Plus.Effect.ChartStandard
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial Module
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {l p r : ℕ}

def stdAtLeast (one : R) (g : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (d q : ℕ) : Query R (Fin p) :=
  chartAny one fun i : Fin (chartCount r d ^ q) =>
    chartIndependent one g (chartStandard one r d) (finFunctionFinEquiv.symm i)

def stdDimension (one : R) (g : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (d q : ℕ) : Query R (Fin p) :=
  .both (stdAtLeast one g d q) (.imp (stdAtLeast one g d (q+1)) (chartOrder one 1 0))

theorem stdDimension_spec (c : R → k) (one : R) (hc : c one = 1)
    (g : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r)) (d q : ℕ) (x : Fin p → Ω) :
    holds c (stdDimension one g d q) x ↔
    finrank Ω ↥((coneIdeal c g x).restrictScalars Ω ⊓
      homogeneousSubmodule (Fin 1 × Fin r) Ω d) + q = chartCount r d := by
  obtain ⟨L,basis⟩ := chart_standard_basis (Ω := Ω) c one hc r d
  let D := degreeRelations L (coneIdeal c g x)
  have test (a : ℕ) : holds c (stdAtLeast one g d a) x ↔
      ∃ pick : Fin a → Fin (chartCount r d), LinearIndependent Ω
        (fun j => D.mkQ (Pi.single (pick j) 1)) := by
    simp only [stdAtLeast,chartAny_spec,chartIndependent_spec c one _ _ _ x L basis]
    symm
    exact (finFunctionFinEquiv : (Fin a → Fin (chartCount r d)) ≃
      Fin (chartCount r d ^ a)).symm.surjective.exists
  rw [stdDimension,holds,holds,test,test,chartOrder_spec]
  have h : ¬ (1 : ℕ) ≤ 0 := by decide
  simp only [h,imp_false,← dimension_criterion]
  have hd := D.finrank_quotient_add_finrank
  rw [Module.finrank_pi,Fintype.card_fin] at hd
  rw [← degreeRelations_finrank L]
  change finrank Ω ((Fin (chartCount r d) → Ω) ⧸ D) = q ↔ finrank Ω D + q = chartCount r d
  omega
end Q473Plus.Effect.Atlas.Query


