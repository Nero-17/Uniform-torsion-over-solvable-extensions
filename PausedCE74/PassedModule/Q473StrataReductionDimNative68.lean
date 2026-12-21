import Q473StrataReductionSpanNative68
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial

theorem reductionDimNative68 {σ K ι : Type*} [Field K] [Fintype σ] [Fintype ι]
    (I : Ideal (MvPolynomial σ K)) (m : ι → σ →₀ ℕ)
    (ctrl : ∀ p ∈ I, p ≠ 0 → ∃ n, p.coeff n ≠ 0 ∧ ∃ i, m i ≤ n)
    (lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) (wf : WellFounded lt)
    (step : ∀ e, (∃ i, m i ≤ e) → Ideal.Quotient.mk I (monomial e 1) ∈
      Submodule.span K {a | ∃ t, lt t e ∧ t.sum (fun _ n => n) ≤ e.sum (fun _ n => n) ∧
        Ideal.Quotient.mk I (monomial t 1) = a}) :
    ringKrullDim (MvPolynomial σ K ⧸ I) =
      ringKrullDim (MvPolynomial σ K ⧸ initialSpanNative38 K m) := by
  apply standardQuotientDimNative68 I m ctrl
  intro w
  obtain ⟨e,he,hw⟩ := wordMonomialNative68 I w
  rw [hw]
  exact reductionSpanNative68 I m lt wf step w.length e he.le

#print axioms reductionDimNative68
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
