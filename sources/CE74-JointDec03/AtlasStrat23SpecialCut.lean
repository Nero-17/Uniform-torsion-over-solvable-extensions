import AtlasStrat23Clear
import AtlasStrat23Special
import AtlasStrat23Compat

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open MvPolynomial Leaf19
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {K B T L : Type} [Field K] [Field L] [Algebra K L]
    (E H : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    (y : B → L) (sub : ∀ p ∈ E, p ∈ H)

noncomputable def chartSpecialCut (sub : ∀ p ∈ E, p ∈ H) :
    (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) →ₐ[K]
    (MvPolynomial (Option T) L ⧸ Ideal.span (fibre_equations H g y)) :=
  Ideal.Quotient.liftₐ (chartIdeal E g)
    ((Ideal.Quotient.mkₐ K (Ideal.span (fibre_equations H g y))).comp (Strat22.chartSubst y))
    (fun p hp => Ideal.Quotient.eq_zero_iff_mem.mpr (Strat22.chartSubst_mem H g y p (by
      have le : chartIdeal E g ≤ chartIdeal H g := by
        apply Ideal.span_mono
        apply Set.insert_subset_insert
        exact Set.image_mono (fun q hq => sub q hq)
      exact le hp)))

theorem chartSpecialCut_zero
    (s : MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)
    (q : MvPolynomial (B ⊕ T) K) (hq : q ∈ H)
    (clear : ∀ I : Ideal (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g),
      s ∈ I ↔ originalMap E g q ∈ I) :
    chartSpecialCut E H g y sub s = 0 := by
  apply (clear (RingHom.ker (chartSpecialCut E H g y sub))).mpr
  change Ideal.Quotient.mk (Ideal.span (fibre_equations H g y))
    (Strat22.chartSubst y (rename some q)) = 0
  rw [Strat22.chartSubst_rename]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨q,hq,rfl⟩))

theorem chartSpecialCut_base (p : MvPolynomial B K) :
    chartSpecialCut E H g y sub (Strat22.chartBaseMap E g p) =
    algebraMap L (MvPolynomial (Option T) L ⧸ Ideal.span (fibre_equations H g y))
      (aeval y p) := by
  apply Strat22.chart_base_compat E g y (chartSpecialCut E H g y sub) _ p
  intro b
  exact Strat22.chartSpecial_base H g y b

theorem chartSpecialCut_vars (i : Option T) :
    ∃ u, chartSpecialCut E H g y sub u =
      Ideal.Quotient.mk (Ideal.span (fibre_equations H g y)) (X i) := by
  cases i with
  | none => exact ⟨Ideal.Quotient.mk (chartIdeal E g) (X none),
      Strat22.chartSpecial_none H g y⟩
  | some t => exact ⟨Ideal.Quotient.mk (chartIdeal E g) (X (some (Sum.inr t))),
      Strat22.chartSpecial_fibre H g y t⟩

#print axioms chartSpecialCut_zero
#print axioms chartSpecialCut_base
#print axioms chartSpecialCut_vars
end Q473Plus.Effect.FiniteProof.Strat23Support
