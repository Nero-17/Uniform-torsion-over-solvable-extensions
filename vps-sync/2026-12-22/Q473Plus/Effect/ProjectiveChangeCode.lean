import Q473Plus.Effect.ChangeFraction
import Q473Plus.Effect.LiveLift
import Q473Plus.Effect.RelationDecision
namespace Q473Plus.Effect.Payload
open Atlas AlgebraicGeometry CategoryTheory Module KaehlerDifferential
variable {K I : Type} [Field K] {n m : ℕ} {X : Scheme.{0}} [IsIntegral X]
  (g : X ⟶ projective I) [Algebra K X.functionField]

theorem projective_fraction (e : Fin n ≃ I) (i j : live g) (k : I) :
    representsFraction (fun r => genericRatios g i (e r))
      ((.var (e.symm k) : Formula K (Fin n)),.var (e.symm j.val)) (genericRatios g j k) := by
  simp only [representsFraction,chartExpression,e.apply_symm_apply]
  have nz : genericRatios g i j.val ≠ 0 := (ratioGeneric_unit g j i).ne_zero
  refine ⟨nz,(eq_div_iff nz).mpr ?_⟩
  have h := congrArg (g.stalkMap (genericPoint X)) (ratio_mul (g (genericPoint X))
    k j.val i.val (live_point g j) (live_point g i))
  erw [map_mul,g.germ_stalkMap_apply,g.germ_stalkMap_apply,g.germ_stalkMap_apply] at h
  exact h

def projectiveChangeCode (P : Matrix (Fin n) (Fin n) (Formula K (Fin n)))
    (σ τ : Fin m → Fin n) (j : Fin n) : FractionPair K n :=
  changeFraction P σ (fun k => .var (τ k)) (fun _ => .var j)

theorem projectiveChangeCode_correct
    [FiniteDimensional X.functionField (KaehlerDifferential K X.functionField)]
    (dim : finrank X.functionField (KaehlerDifferential K X.functionField) = m)
    (A B : CrossChart K X.functionField m) (e : Fin A.n ≃ I) (d : Fin B.n ≃ I)
    (i j : live g) (ha : A.x = fun r => genericRatios g i (e r))
    (hb : B.x = fun r => genericRatios g j (d r))
    (P : Matrix (Fin A.n) (Fin A.n) (Formula K (Fin A.n)))
    (hP : ∀ r s, chartExpression A.x (P r s) = A.P r s) :
    representsFraction A.x
      (projectiveChangeCode P A.σ (fun k => e.symm (d (B.σ k))) (e.symm j.val))
      ((A.basis dim).det (B.basis dim)) := by
  apply changeFraction_correct dim A B P hP
  intro k
  rw [CrossChart.samples,ha,hb]
  exact projective_fraction g e i j (d (B.σ k))

end Q473Plus.Effect.Payload
