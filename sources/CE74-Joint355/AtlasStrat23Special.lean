import AtlasStrat23Projection
import SearchLeaf19Ideal

namespace Q473Plus.Effect.FiniteProof.Strat22
open MvPolynomial Leaf19
variable {K B T L : Type} [Field K] [Field L] [Algebra K L]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K) (y : B → L)

noncomputable def chartSubst : MvPolynomial (Option (B ⊕ T)) K →ₐ[K]
    MvPolynomial (Option T) L :=
  aeval (fun i => Option.elim i (X none) (Sum.elim (fun b => C (y b)) (fun t => X (some t))))

theorem chartSubst_rename (p : MvPolynomial (B ⊕ T) K) :
    chartSubst y (rename some p) = specialise y p := by
  have h : (chartSubst y).comp (rename some) =
      (aeval (Sum.elim (fun b => C (y b)) (fun t : T => X (some t))) :
        MvPolynomial (B ⊕ T) K →ₐ[K] MvPolynomial (Option T) L) := by
    ext i
    simp [chartSubst]
  exact DFunLike.congr_fun h p

theorem chartSubst_mem (p : MvPolynomial (Option (B ⊕ T)) K) (hp : p ∈ chartIdeal E g) :
    chartSubst y p ∈ Ideal.span (fibre_equations E g y) := by
  suffices h : chartIdeal E g ≤ Ideal.comap (chartSubst y)
      (Ideal.span (fibre_equations E g y)) from h hp
  apply Ideal.span_le.mpr
  intro q hq
  change chartSubst y q ∈ Ideal.span (fibre_equations E g y)
  apply Ideal.subset_span
  rcases hq with rfl | ⟨r,hr,rfl⟩
  · rw [map_sub, map_mul, map_one, chartSubst_rename]
    have hn : chartSubst (K := K) (T := T) y (X none) = X none := by simp [chartSubst]
    rw [hn]
    exact Set.mem_insert _ _
  · rw [chartSubst_rename]
    exact Set.mem_insert_of_mem _ ⟨r,hr,rfl⟩

noncomputable def chartSpecial :
    (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) →ₐ[K]
    (MvPolynomial (Option T) L ⧸ Ideal.span (fibre_equations E g y)) :=
  Ideal.Quotient.liftₐ (chartIdeal E g)
    ((Ideal.Quotient.mkₐ K (Ideal.span (fibre_equations E g y))).comp (chartSubst y))
    (fun p hp => Ideal.Quotient.eq_zero_iff_mem.mpr (chartSubst_mem E g y p hp))

theorem chartSpecial_mk (p : MvPolynomial (Option (B ⊕ T)) K) :
    chartSpecial E g y (Ideal.Quotient.mkₐ K (chartIdeal E g) p) =
    Ideal.Quotient.mkₐ L (Ideal.span (fibre_equations E g y)) (chartSubst y p) := rfl

theorem chartSpecial_base (b : B) :
    chartSpecial E g y (Ideal.Quotient.mkₐ K (chartIdeal E g) (X (some (Sum.inl b)))) =
    algebraMap L (MvPolynomial (Option T) L ⧸ Ideal.span (fibre_equations E g y)) (y b) := by
  rw [chartSpecial_mk, chartSubst, aeval_X]
  exact (Ideal.Quotient.mkₐ L (Ideal.span (fibre_equations E g y))).commutes (y b)

theorem chartSpecial_fibre (t : T) :
    chartSpecial E g y (Ideal.Quotient.mkₐ K (chartIdeal E g) (X (some (Sum.inr t)))) =
    Ideal.Quotient.mkₐ L (Ideal.span (fibre_equations E g y)) (X (some t)) := by
  rw [chartSpecial_mk, chartSubst, aeval_X]
  rfl

theorem chartSpecial_none :
    chartSpecial E g y (Ideal.Quotient.mkₐ K (chartIdeal E g) (X none)) =
    Ideal.Quotient.mkₐ L (Ideal.span (fibre_equations E g y)) (X none) := by
  rw [chartSpecial_mk, chartSubst, aeval_X]
  rfl

#print axioms chartSpecial
end Q473Plus.Effect.FiniteProof.Strat22
