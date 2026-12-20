import SearchDiscThreshold
import SearchDiscColumns

namespace Q473Plus.Effect.FiniteProof
variable {L : Type} [Field L] [NumberField L] [DecidableEq L] {r : ℕ}

theorem integralPowerCut_spec (p : PowerBasis ℚ L) (ha : IsIntegral ℤ p.gen)
    (N : ℤ) {h : ℝ}
    (bound : h / p.dim ≤ (h / p.dim)/2 + Real.log (NumberField.discr L).natAbs / p.dim +
      powerCut (fun k => p.gen ^ (k : Fin p.dim).val)
        (by simpa only [p.basis_eq_pow] using discColumns p ha) N) :
    h ≤ h/2 + Real.log (NumberField.discr L).natAbs / p.dim + N := by
  apply powerCut_spec (fun k : Fin p.dim => p.gen ^ k.val)
    (by simpa only [p.basis_eq_pow] using discColumns p ha)
    p.basis (fun i => (p.basis_eq_pow i).symm) _ N bound
  intro i
  rw [p.basis_eq_pow]
  exact ha.pow _

#print axioms integralPowerCut_spec
end Q473Plus.Effect.FiniteProof
