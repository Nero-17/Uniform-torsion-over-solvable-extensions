import Q473Plus.Effect.FractionSubstitution
import Q473Plus.Effect.DenominatorSearch
namespace Q473Plus.Effect.Payload
open Atlas
variable {K S J : Type} [Field K] [Field S] [Algebra K S] {m n : ℕ}
    (test : Formula K (Fin m) → Bool) (X : J → Fin n → FractionPair K m)
    (H T : J → J → FractionPair K m) (i : J)

def encodedDenCheck [Fintype J] (c : DenCode K J n) : Bool :=
  let b := fun q => FractionPair.subst (X q) (c.2.2 q).1
  decide (fractionTest test (b i) (FractionPair.coeff (0 : K)) ≠ true ∧
    fractionTest test (FractionPair.mul (b i) (FractionPair.subst (X i) c.2.1))
      (FractionPair.coeff (1 : K)) = true ∧
    ∀ q, fractionTest test (b q)
      (FractionPair.mul (b i) (FractionPair.pow (H i q) c.1)) = true ∧
      fractionTest test (FractionPair.subst (X q) (c.2.2 q).2.2)
        (FractionPair.mul (T i q) (FractionPair.pow (b q) (c.2.2 q).2.1)) = true)

variable (v : Fin m → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (x : J → Fin n → S) (h t : J → Sˣ)
    (hx : ∀ q k, representsFraction v (X q k) (x q k))
    (hh : ∀ j q, representsFraction v (H j q) ((h q : S)/(h j : S)))
    (ht : ∀ j q, representsFraction v (T j q) ((t j : S)/(t q : S)))

include hz in
theorem fractionTest_eval {a b : S} {p q : FractionPair K m}
    (hp : representsFraction v p a) (hq : representsFraction v q b) :
    fractionTest test p q = true ↔ a = b := by
  rw [fractionTest,hz,chartExpression,chartExpression,chartExpression,
    sub_eq_zero,hp.2,hq.2,div_eq_div_iff hp.1 hq.1]

include hz hx hh ht in
theorem encodedDenCheck_eq [Fintype J] [DecidableEq S] :
    encodedDenCheck test X H T i = denCheck (K := K) x h t i := by
  funext c
  apply Bool.eq_iff_iff.mpr
  have hb := fun q => FractionPair.subst_rep (hx q) (c.2.2 q).1
  have zero : representsFraction v (FractionPair.coeff (0 : K)) (0 : S) := by
    simpa using FractionPair.coeff_rep v (0 : K)
  have one : representsFraction v (FractionPair.coeff (1 : K)) (1 : S) := by
    simpa using FractionPair.coeff_rep v (1 : K)
  have he := @fractionTest_eval K S _ _ _ m test v hz
  simp only [encodedDenCheck,denCheck,decide_eq_true_eq,ne_eq]
  rw [he (hb i) zero,he (FractionPair.mul_rep (hb i) (FractionPair.subst_rep (hx i) c.2.1)) one]
  apply and_congr
  · simp only [denValue,div_eq_zero_iff,pow_ne_zero _ (h i).ne_zero,or_false]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro q
  rw [he (hb q) (FractionPair.mul_rep (hb i) (FractionPair.pow_rep (hh i q) c.1)),
    he (FractionPair.subst_rep (hx q) _) (FractionPair.mul_rep (ht i q)
      (FractionPair.pow_rep (hb q) _))]
  rw [denValue,div_pow,div_mul_eq_mul_div _ ((h i:S)^c.1) ((h q:S)^c.1),← mul_div_assoc]

end Q473Plus.Effect.Payload
