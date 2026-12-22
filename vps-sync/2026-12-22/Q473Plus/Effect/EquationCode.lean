import Q473Plus.Effect.EquationFirst
import Q473Plus.Effect.CutCode
import Q473Plus.Effect.EncodedDenCheck
namespace Q473Plus.Effect.Payload
open Atlas
variable {K S : Type} [Field K] [Field S] [Algebra K S] [Encodable K]
    {l n : ℕ} (test : Formula K (Fin n) → Bool)
    (m : ℕ) (X : Fin l → FractionPair K n) (z : FractionPair K n) (q : Fin l)

def equationCheck (p : ℕ × ℕ) : Bool :=
  fractionTest test (cutCode X (equationCoeff K l m p.1 p.2))
    (FractionPair.mul z (FractionPair.pow (X q) p.1))

def equationOutput (hit : ∃ p, equationCheck test m X z q p = true) :
    Σ d : ℕ, (Fin d → Fin l) → K :=
  let p := pairScan (equationCheck test m X z q) hit
  ⟨m+p.1,equationCoeff K l m p.1 p.2⟩

variable [DecidableEq S] (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (H : Fin l → S) (s : S)
    (hx : ∀ i, representsFraction v (X i) (H i)) (hs : representsFraction v z s)

include hz hx hs in
theorem equationCheck_eq :
    equationCheck test m X z q = equationPredicate K m H s q := by
  funext p
  apply Bool.eq_iff_iff.mpr
  rw [equationCheck,equationPredicate,decide_eq_true_eq]
  exact fractionTest_eval test v hz (cutCode_rep hx (equationCoeff K l m p.1 p.2))
    (FractionPair.mul_rep hs (FractionPair.pow_rep (hx q) p.1))
end Q473Plus.Effect.Payload

