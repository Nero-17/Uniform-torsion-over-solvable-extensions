import Q473Plus.Effect.RecoverDenominator
import Q473Plus.Effect.PivotUnitCode
namespace Q473Plus.Effect.Payload
open Atlas AlgebraicGeometry CategoryTheory
variable {K J I : Type} [Field K] {n m : ℕ}

def recoveredUnitCode (test : Formula K (Fin n) → Bool) (anchor : Fin n)
    (idx : J → Fin n) (D : Fin m → Fin n) (cut : J → Formula K (Fin n))
    (i : J) (out : ℕ × (J → Formula K (Fin (m+1)))) : FractionPair K n :=
  FractionPair.div test
    (FractionPair.subst (overlapCode test (idx i) D (cut i)) (out.2 i))
    (FractionPair.pow (pivotUnitCode anchor idx i) out.1)

set_option maxHeartbeats 550000 in
theorem recoveredUnitCode_correct {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
    (e : Fin n ≃ I) (d : Fin m ≃ live g) (base : live g)
    (test : Formula K (Fin n) → Bool)
    (hz : letI := baseField π
          ∀ p, test p = true ↔ chartExpression (fun k => genericRatios g base (e k)) p = 0)
    (idx : J → live g) (cut : J → Formula K (Fin n))
    (i : J) (out : ℕ × (J → Formula K (Fin (m+1)))) :
    letI := baseField π
    letI : ∀ j : live g, Nonempty (projectiveOpen g j) := fun j => j.property
    letI : ∀ j : live g, Algebra K Γ(X,projectiveOpen g j) :=
      fun j => (baseRing π (projectiveOpen g j)).toAlgebra
    let s := fun j => chartExpression (fun k => allRatio g (e k) (idx j)) (cut j)
    let x := fun j => (Fin.cons (X.germToFunctionField _ (s j))⁻¹
      (fun k => X.germToFunctionField _ (projectiveRatio g (d k) (idx j))) :
      Fin (m+1) → X.functionField)
    let h := fun j => pivots g (idx j)
    ∀ (A : J → Subalgebra K X.functionField) (t : J → X.functionFieldˣ)
      (valid : readsDenominator x A h t i out),
      representsFraction (fun k => genericRatios g base (e k))
        (recoveredUnitCode test (e.symm (has_live g).some.val)
          (fun j => e.symm (idx j).val) (fun k => e.symm (d k).val) cut i out)
        ((recoverDenominator x A h t i out valid).val : X.functionField) := by
  intro s x h A t valid
  let _ := baseField π
  let _ : ∀ j : live g, Nonempty (projectiveOpen g j) := fun j => j.property
  let _ : ∀ j : live g, Algebra K Γ(X,projectiveOpen g j) :=
    fun j => (baseRing π (projectiveOpen g j)).toAlgebra
  have hx : ∀ k, representsFraction (fun r => genericRatios g base (e r))
      (overlapCode test (e.symm (idx i).val) (fun k => e.symm (d k).val) (cut i) k)
      (x i k) := by
    have hs : X.germToFunctionField _ (s i) =
        chartExpression (fun r => genericRatios g (idx i) (e r)) (cut i) :=
      expression_map (chartEmbedding π (projectiveOpen g (idx i)))
        (fun r => allRatio g (e r) (idx i)) (cut i)
    unfold x
    rw [hs]
    exact overlapCode_rep g e d base (idx i) test hz (cut i)
  exact FractionPair.div_rep hz (FractionPair.subst_rep hx (out.2 i))
    (FractionPair.pow_rep (pivotUnitCode_correct g e base idx i) out.1)

end Q473Plus.Effect.Payload
