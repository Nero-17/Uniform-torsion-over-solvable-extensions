import Q473Plus.Effect.PivotUnitCode

namespace Q473Plus.Effect.Payload
open Atlas CategoryTheory AlgebraicGeometry
variable {K I J : Type} [Field K] {n : ℕ}
    {X : Scheme.{0}} [IsIntegral X] [Algebra K X.functionField]
    (g : X ⟶ projective I) (e : Fin n ≃ I) (base : live g)

theorem scalePivotUnitCode_correct (idx : J → live g) (j : J) :
    representsFraction (K := K) (fun r => genericRatios g base (e r))
      (pivotUnitCode (e.symm base.val) (fun k => e.symm (idx k).val) j)
      ((pivots g (idx j) : X.functionField) / (pivots g base : X.functionField)) := by
  rw [← projective_ratios]
  exact projective_fraction g e base (idx j) base.val

theorem scalePivotInvCode_correct {l : ℕ} (d : Fin l ≃ live g) {W : Type}
    (H : Fin l → X.functionField × W)
    (he : ∀ q, (H q).1 = (pivots g (d q) : X.functionField)⁻¹) (q : Fin l) :
    representsFraction (K := K) (fun r => genericRatios g base (e r))
      (pivotInvCode (e.symm base.val) (fun k => e.symm (d k).val) q)
      ((H q).1 * (pivots g base : X.functionField)) := by
  rw [he,mul_comm,← div_eq_mul_inv,← projective_ratios]
  exact projective_fraction g e base base (d q).val

end Q473Plus.Effect.Payload

