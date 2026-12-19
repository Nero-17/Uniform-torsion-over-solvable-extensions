import Q473Plus.Effect.PivotCode
namespace Q473Plus.Effect.Payload
open Atlas CategoryTheory AlgebraicGeometry
variable {K I J : Type} [Field K] {n : ℕ}

def pivotUnitCode (anchor : Fin n) (j : J → Fin n) (q : J) : FractionPair K n :=
  (.var anchor,.var (j q))

def pivotInvCode (anchor : Fin n) (j : J → Fin n) (q : J) : FractionPair K n :=
  (.var (j q),.var anchor)

variable {X : Scheme.{0}} [IsIntegral X] [Algebra K X.functionField]
    (g : X ⟶ projective I) (e : Fin n ≃ I) (base : live g) (idx : J → live g) (q : J)

theorem pivotUnitCode_correct :
    representsFraction (K := K) (fun r => genericRatios g base (e r))
      (pivotUnitCode (e.symm (has_live g).some.val) (fun k => e.symm (idx k).val) q)
      (pivots g (idx q) : X.functionField) :=
  projective_fraction g e base (idx q) (has_live g).some.val

theorem pivotInvCode_correct :
    representsFraction (K := K) (fun r => genericRatios g base (e r))
      (pivotInvCode (e.symm (has_live g).some.val) (fun k => e.symm (idx k).val) q)
      (pivots g (idx q) : X.functionField)⁻¹ := by
  have h := pivotUnitCode_correct (K := K) g e base idx q
  refine ⟨?_, ?_⟩
  · simp only [pivotInvCode, chartExpression, e.apply_symm_apply]
    exact (ratioGeneric_unit g (has_live g).some base).ne_zero
  · rw [h.2,inv_div]
    rfl

end Q473Plus.Effect.Payload
