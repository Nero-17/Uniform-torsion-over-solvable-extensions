import SearchDiscBound
import SearchThresholdActual

namespace Q473Plus.Effect.FiniteProof
variable {L : Type} [Field L] [DecidableEq L] {r : ℕ}

def powerCut (w : Fin r → L)
    (hit : ∀ i j, ∃ n, traceColumnTest w i j n = true) (N : ℤ) : ℤ :=
  absoluteCut N (discCodeBound (basisMatrixCode w hit))

theorem powerCut_spec [NumberField L] (w : Fin r → L)
    (hit : ∀ i j, ∃ n, traceColumnTest w i j n = true)
    (b : Module.Basis (Fin r) ℚ L) (hw : ∀ i, w i = b i)
    (integral : ∀ i, IsIntegral ℤ (b i)) (N : ℤ) {h : ℝ}
    (bound : h / r ≤ (h / r)/2 + Real.log (NumberField.discr L).natAbs / r +
      powerCut w hit N) :
    h ≤ h/2 + Real.log (NumberField.discr L).natAbs / r + N := by
  have deg : r = Module.finrank ℚ L := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  apply normalize_cut_bound_actual L r (discCodeBound (basisMatrixCode w hit)) deg _ N bound
  have hd := absoluteDisc_le_basisDisc b integral
  have eq : discCode (basisMatrixCode w hit) = Algebra.discr ℚ b := by
    apply discCode_eq
    intro i j
    have col := of_decide_eq_true (Nat.find_spec (hit i j))
    simpa only [hw, basisMatrixCode, Matrix.of_apply] using col
  rw [← eq] at hd
  exact natAbs_le_discCodeBound _ _ hd

#print axioms powerCut_spec
end Q473Plus.Effect.FiniteProof
