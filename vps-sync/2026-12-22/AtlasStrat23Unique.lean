import AtlasStrat23Eval

namespace Q473Plus.Effect.FiniteProof.Strat22
open MvPolynomial

variable {K B T L : Type} [Field K] [Field L] [Algebra K L]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)

theorem chartEval_unique (y : B ⊕ T → L)
    (x z : (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) →ₐ[K] L)
    (hx : ∀ p : MvPolynomial (B ⊕ T) K,
      x (Ideal.Quotient.mkₐ K (chartIdeal E g) (rename some p)) = aeval y p)
    (hz : ∀ p : MvPolynomial (B ⊕ T) K,
      z (Ideal.Quotient.mkₐ K (chartIdeal E g) (rename some p)) = aeval y p) :
    x = z := by
  let m := Ideal.Quotient.mkₐ K (chartIdeal E g)
  have h : m (X none) * m (rename some g) = 1 := by
    apply sub_eq_zero.mp
    rw [← map_mul, ← map_one m, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
  have hg := ((chartEval_iff E g y).mp ⟨x,hx⟩).2
  have he : x.comp m = z.comp m := by
    ext i
    cases i with
    | some j =>
      have hj := (hx (X j)).trans (hz (X j)).symm
      rw [rename_X] at hj
      exact hj
    | none =>
      change x (m (X none)) = z (m (X none))
      apply mul_right_cancel₀ hg
      calc
        x (m (X none)) * aeval y g = x 1 := by
          rw [← hx g, ← map_mul, h]
        _ = z 1 := by rw [map_one, map_one]
        _ = z (m (X none)) * aeval y g := by
          rw [← hz g, ← map_mul, h]
  apply DFunLike.ext
  intro u
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective u
  exact DFunLike.congr_fun he p

#print axioms chartEval_unique
end Q473Plus.Effect.FiniteProof.Strat22
