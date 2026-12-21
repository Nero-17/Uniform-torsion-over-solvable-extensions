import Q473HilbertChartRowsEvaluation
namespace Q473Plus.Effect.Payload.HilbertSingle

variable {K L G : Type} [Field K] [Field L] [Algebra K L] {n d : ℕ} [Fintype G]

theorem chartRows_zero_locus473 (p : G ↪ Exp n d)
    (z : Free p → K) (x : Fin n → L) :
    Ideal.map (MvPolynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom K) z))
        (rowIdeal (universalRows p)) ≤
      RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom ↔
      ∀ i, (∑ e, algebraMap K L (chartRow p (pad p z) i e) *
        ∏ j, x j ^ e.val j) = 0 := by
  rw [universal_ideal p z]
  exact rowIdeal_le_evalKer473 (chartRow p (pad p z)) x

theorem chartRows_explicit473 (p : G ↪ Exp n d)
    (z : Free p → K) (x : Fin n → L) :
    Ideal.map (MvPolynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom K) z))
        (rowIdeal (universalRows p)) ≤
      RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom ↔
      ∀ i, (∑ e : Exp n d, algebraMap K L
        (if p i = e then 1 else if h : ∃ j, p j = e then 0 else z (i, ⟨e,h⟩)) *
        ∏ j, x j ^ e.val j) = 0 := by
  rw [chartRows_zero_locus473]
  apply forall_congr'
  intro i
  apply Iff.of_eq
  apply congrArg (fun a : L => a = 0)
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : ∃ j, p j = e
  · simp only [chartRow, pad, if_pos h, dif_pos h]
  · simp only [chartRow, pad, if_neg h, dif_neg h]

end Q473Plus.Effect.Payload.HilbertSingle

