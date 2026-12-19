import Q473Plus.Effect.FractionProd
import Q473Plus.Effect.FractionSum
import Q473Plus.Effect.TargetFirst
namespace Q473Plus.Effect.Payload
open Atlas
open FractionPair
variable {K S J : Type} [Field K] [Field S] [Algebra K S] [Fintype J] [Encodable J]
  [Encodable K] {l n : ℕ} (test : Formula K (Fin n) → Bool)
  (b a : ℕ) (X : Fin l → FractionPair K n) (z : FractionPair K n) (Y : J → FractionPair K n)

def targetCheck (p : ℕ × ℕ) : Bool :=
  decide (∀ i j q, fractionTest test
    (sumCode fun w => FractionPair.mul (FractionPair.coeff (targetCoeff K J l b a p.1 p.2 (i,j,q) w))
      (prodCode fun k => prodCode fun u => X (w k u)))
    (FractionPair.mul z (FractionPair.mul (X i)
      (FractionPair.pow (FractionPair.mul (Y j) (FractionPair.pow (X q) p.1)) a))) = true)

variable [DecidableEq S] (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
  (H : Fin l → S) (s : S) (T : J → S)
  (hx : ∀ i, representsFraction v (X i) (H i)) (hs : representsFraction v z s)
  (hy : ∀ j, representsFraction v (Y j) (T j))

include hz hx hs hy in
theorem targetCheck_eq :
    targetCheck test b a X z Y = targetPredicate K b a H s T := by
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [targetCheck,targetPredicate,decide_eq_true_eq]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply forall_congr'
  intro q
  simp only [Algebra.smul_def]
  apply fractionTest_eval test v hz
  · apply sumCode_rep
    intro w
    apply mul_rep (coeff_rep v _)
    apply prodCode_rep
    intro k
    apply prodCode_rep
    intro u
    exact hx _
  · exact mul_rep hs (mul_rep (hx i) (pow_rep (mul_rep (hy j) (pow_rep (hx q) p.1)) a))
end Q473Plus.Effect.Payload
