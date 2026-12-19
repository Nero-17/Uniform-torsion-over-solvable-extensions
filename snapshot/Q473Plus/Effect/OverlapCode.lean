import Q473Plus.Effect.ProjectiveChangeCode
import Q473Plus.Effect.FractionSubstitution
namespace Q473Plus.Effect.Payload
open Atlas AlgebraicGeometry CategoryTheory
variable {K I : Type} [Field K] {n m : ℕ} {X : Scheme.{0}} [IsIntegral X]

def overlapCode (test : Formula K (Fin n) → Bool) (j : Fin n) (D : Fin m → Fin n)
    (p : Formula K (Fin n)) : Fin (m+1) → FractionPair K n :=
  Fin.cons (FractionPair.inv test (FractionPair.subst (fun r => (.var r, .var j)) p))
    (fun k => (.var (D k), .var j))

theorem overlapCode_rep (g : X ⟶ projective I) [Algebra K X.functionField]
    (e : Fin n ≃ I) (d : Fin m ≃ live g) (base i : live g)
    (test : Formula K (Fin n) → Bool)
    (hz : ∀ u, test u = true ↔ chartExpression (fun r => genericRatios g base (e r)) u = 0)
    (p : Formula K (Fin n)) :
    let _ : Nonempty (projectiveOpen g i) := i.property
    ∀ k, representsFraction (fun r => genericRatios g base (e r))
      (overlapCode test (e.symm i.val) (fun k => e.symm (d k).val) p k)
      ((Fin.cons (chartExpression (fun r => genericRatios g i (e r)) p)⁻¹
        (fun k => X.germToFunctionField _ (projectiveRatio g (d k) i)) :
        Fin (m+1) → X.functionField) k) := by
  intro _ k
  cases k using Fin.cases with
  | zero =>
    apply FractionPair.inv_rep hz
    apply FractionPair.subst_rep
    intro r
    simpa only [Equiv.symm_apply_apply] using projective_fraction (K := K) g e base i (e r)
  | succ k =>
    exact projective_fraction (K := K) g e base i (d k).val

end Q473Plus.Effect.Payload
