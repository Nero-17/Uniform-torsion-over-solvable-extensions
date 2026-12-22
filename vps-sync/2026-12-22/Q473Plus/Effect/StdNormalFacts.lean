import Q473Plus.Effect.StdNormalDim
import Q473Plus.Effect.StdDimensionQuery
import Q473Plus.Effect.ChartSpan
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial Module
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {p r : ℕ}

set_option maxHeartbeats 1800000 in
theorem stdNormalFacts (c : R → k) (one : R) (hc : c one = 1)
    (d q : ℕ) (slot : Fin (chartCount r d) → Fin (chartCount r d) → Fin p) (x : Fin p → Ω) :
    let mon := chartStandard one r d
    let g := chartFormula one mon slot
    let P := coneIdeal c g x
    holds c (chartNormalQuery one mon slot q) x →
    (finrank Ω ↥(P.restrictScalars Ω ⊓ homogeneousSubmodule (Fin 1 × Fin r) Ω d) + q =
      chartCount r d) ∧
    Ideal.span (Set.range fun i => (g i).poly (familyCoeff c x)) = degreeSpan P d := by
  intro mon g P h
  obtain ⟨L,basis⟩ := chart_standard_basis (Ω := Ω) c one hc r d
  rw [chartNormalQuery_spec c one mon slot q x L basis] at h
  refine ⟨?_,chart_span c one mon slot x L basis P _ h⟩
  let D := degreeRelations L P
  have hd := D.finrank_quotient_add_finrank
  rw [Module.finrank_pi,Fintype.card_fin,normal_finrank _ D _ h] at hd
  rw [← degreeRelations_finrank L,add_comm]
  exact hd
end Q473Plus.Effect.Atlas.Query

