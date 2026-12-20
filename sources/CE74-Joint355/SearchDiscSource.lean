import SearchPowerCut

namespace Q473Plus.Effect.FiniteProof
variable {L : Type} [Field L] [NumberField L] [DecidableEq L]

theorem powerBasis_discBound (p : PowerBasis ℚ L) (ha : IsIntegral ℤ p.gen) :
    ∃ hit : ∀ i j, ∃ n, traceColumnTest (fun k : Fin p.dim => p.gen ^ k.val) i j n = true,
      (NumberField.discr L).natAbs ≤
        discCodeBound (basisMatrixCode (fun k : Fin p.dim => p.gen ^ k.val) hit) := by
  have hw : (fun k : Fin p.dim => p.gen ^ k.val) = (fun k => p.basis k) :=
    funext fun k => (p.basis_eq_pow k).symm
  rw [hw]
  refine ⟨discColumns p ha, ?_⟩
  have hu := absoluteDisc_le_basisDisc p.basis (by
    intro i
    rw [p.basis_eq_pow]
    exact ha.pow _)
  rw [← discCode_power p (discColumns p ha)] at hu
  exact natAbs_le_discCodeBound _ _ hu

#print axioms powerBasis_discBound
end Q473Plus.Effect.FiniteProof
