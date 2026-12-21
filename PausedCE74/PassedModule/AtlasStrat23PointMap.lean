import AtlasStrat23Eval
import AtlasStrat23Support
namespace Q473Plus.Effect.FiniteProof.Strat22
open MvPolynomial
variable {K B T L : Type} [Field K] [Field L] [Algebra K L]

theorem chartPointMap (E G : List (MvPolynomial (B ⊕ T) K))
    (b : B → L) (v : T → L) :
    (∃ x : (MvPolynomial (Option (B ⊕ T)) K ⧸ Strat23Support.chartIdeal E G.prod) →ₐ[K] L,
      x.comp (chartBaseMap E G.prod) = aeval b ∧
      ∀ p : MvPolynomial (B ⊕ T) K,
        x (Ideal.Quotient.mkₐ K (chartIdeal E G.prod) (rename some p)) =
          aeval (Sum.elim b v) p) ↔
    (∀ p ∈ E, aeval (Sum.elim b v) p = 0) ∧
      ∀ p ∈ G, aeval (Sum.elim b v) p ≠ 0 := by
  have prod : aeval (Sum.elim b v) G.prod ≠ 0 ↔
      ∀ p ∈ G, aeval (Sum.elim b v) p ≠ 0 := by
    induction G with
    | nil => simp
    | cons p G ih => simp [mul_ne_zero_iff, ih]
  rw [← prod, ← chartEval_iff]
  constructor
  · rintro ⟨x,_,h⟩
    exact ⟨x,h⟩
  rintro ⟨x,h⟩
  refine ⟨x,chartPointProjection E G.prod x b ?_,h⟩
  intro i
  have e := h (X (Sum.inl i))
  rw [rename_X,aeval_X] at e
  exact e

#print axioms chartPointMap
end Q473Plus.Effect.FiniteProof.Strat22
