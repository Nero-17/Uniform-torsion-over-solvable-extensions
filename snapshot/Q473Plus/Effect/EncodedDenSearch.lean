import Q473Plus.Effect.EncodedDenCheck
import Q473Plus.Effect.DenominatorScan
namespace Q473Plus.Effect.Payload
open Atlas
variable {K S J : Type} [Field K] [Field S] [Algebra K S] {m n : ℕ}
  [Fintype J] [Encodable K] [Encodable J]

def encodedDenSearch (test : Formula K (Fin m) → Bool)
    (X : J → Fin n → FractionPair K m) (H T : J → J → FractionPair K m)
    (hit : ∀ i, ∃ c, encodedDenCheck test X H T i c = true) (i : J) : DenCode K J n :=
  (scanDenCode (encodedDenCheck test X H T i) (hit i)).val

theorem encodedDenSearch_correct [DecidableEq S]
    (test : Formula K (Fin m) → Bool) (X : J → Fin n → FractionPair K m)
    (H T : J → J → FractionPair K m) (v : Fin m → S)
    (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (x : J → Fin n → S) (A : J → Subalgebra K S) (h t : J → Sˣ)
    (hx : ∀ q k, representsFraction v (X q k) (x q k))
    (hh : ∀ j q, representsFraction v (H j q) ((h q : S)/(h j : S)))
    (ht : ∀ j q, representsFraction v (T j q) ((t j : S)/(t q : S)))
    (coord : ∀ q, A q = Algebra.adjoin K (Set.range (x q)))
    (ok : ∀ i, ∃ f d, denominatorSpec A h t i f d) :
    ∃ hit : ∀ i, ∃ c, encodedDenCheck test X H T i c = true, ∀ i,
      let c := encodedDenSearch test X H T hit i
      let data := (searchDenominator x A h t i coord (ok i)).val
      data.2 = c.1 ∧ ∀ q, chartExpression (x q) (c.2.2 q).1 = (data.1:S) * (h q:S)^data.2 := by
  choose hit spec using fun i => scanDenCode_agrees x A h t i coord (ok i) _
    (encodedDenCheck_eq test X H T i v hz x h t hx hh ht)
  refine ⟨hit,fun i => ⟨(spec i).1,fun q => ?_⟩⟩
  rw [(spec i).1,(spec i).2.1]
  exact (spec i).2.2 q

end Q473Plus.Effect.Payload
