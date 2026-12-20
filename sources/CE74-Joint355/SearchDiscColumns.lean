import SearchDiscCode
import Mathlib.RingTheory.Adjoin.PowerBasis

namespace Q473Plus.Effect.FiniteProof
variable {L : Type} [Field L] [NumberField L] [DecidableEq L]

theorem discColumns (p : PowerBasis ℚ L) (h : IsIntegral ℤ p.gen) :
    ∀ i j, ∃ n, traceColumnTest (fun k => p.basis k) i j n = true := by
  intro i j
  have coords (k : Fin p.dim) : ∃ z : ℤ,
      (z : ℚ) = p.basis.repr (p.basis i * p.basis j) k := by
    rw [p.basis_eq_pow i, p.basis_eq_pow j, ← pow_add]
    exact IsIntegrallyClosed.isIntegral_iff.mp
      (PowerBasis.repr_gen_pow_isIntegral (B := p) h
        (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h) _ k)
  choose z hz using coords
  refine ⟨Encodable.encode z, ?_⟩
  rw [traceColumnTest, decide_eq_true_eq]
  simp only [traceColumn, Encodable.encodek, Option.getD_some]
  calc
    _ = ∑ k, p.basis.repr (p.basis i * p.basis j) k • p.basis k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← hz k, Int.cast_smul_eq_zsmul]
    _ = _ := p.basis.sum_repr _

theorem integralPowerDisc (p : PowerBasis ℚ L) (h : IsIntegral ℤ p.gen) :
    discCode (basisMatrixCode (fun k => p.basis k) (discColumns p h)) =
      Algebra.discr ℚ p.basis :=
  discCode_power p (discColumns p h)

#print axioms integralPowerDisc
end Q473Plus.Effect.FiniteProof
