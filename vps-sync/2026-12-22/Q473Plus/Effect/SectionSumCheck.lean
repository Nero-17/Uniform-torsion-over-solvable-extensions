import Q473Plus.Effect.FractionProd
import Q473Plus.Effect.FractionSum
import Q473Plus.Effect.EncodedDenCheck
namespace Q473Plus.Effect.Payload
open Atlas
open FractionPair
variable {K S J : Type} [Field K] [Field S] [Algebra K S] [Fintype J] 
   {l n : ℕ} (test : Formula K (Fin n) → Bool)
  (e b c : ℕ) (X : Fin l → FractionPair K n) (z : FractionPair K n) (Y : J → FractionPair K n)

  (U : Fin l × (J × Fin l) → (Fin e → Fin (b+c) → Fin l) → K)

def sectionSumCheck : Bool :=
  decide (∀ i j q, fractionTest test
    (sumCode fun w => FractionPair.mul (FractionPair.coeff (U (i,j,q) w))
      (prodCode fun k => prodCode fun u => X (w k u)))
    (FractionPair.mul z (FractionPair.mul (X i)
      (FractionPair.pow (FractionPair.mul (Y j) (FractionPair.pow (X q) c)) e))) = true)

variable (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
  (H : Fin l → S) (s : S) (T : J → S)
  (hx : ∀ i, representsFraction v (X i) (H i)) (hs : representsFraction v z s)
  (hy : ∀ j, representsFraction v (Y j) (T j))

include hz hx hs hy in
theorem sectionSumCheck_iff :
    sectionSumCheck test e b c X z Y U = true ↔
    ∀ i j q, ∑ w, U (i,j,q) w • (∏ k, ∏ u, H (w k u)) =
      s * (H i * (T j * H q ^ c)^e) := by
  rw [sectionSumCheck,decide_eq_true_eq]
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
  · exact mul_rep hs (mul_rep (hx i) (pow_rep (mul_rep (hy j) (pow_rep (hx q) c)) e))
end Q473Plus.Effect.Payload
