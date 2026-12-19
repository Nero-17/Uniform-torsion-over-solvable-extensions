import Q473Plus.Effect.PatchRelations
import Q473Plus.Effect.ChartQuotient
namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
variable {K F : Type} [Field K] [Field F] [Algebra K F] {n : ℕ}

abbrev FractionPair (K : Type) (n : ℕ) := Formula K (Fin n) × Formula K (Fin n)

def IdealTestCorrect (eqs : List (Formula K (Fin n)))
    (test : Formula K (Fin n) → Bool) : Prop :=
  ∀ p, test p = true ↔ p.poly id ∈
    Ideal.span ((fun u : Formula K (Fin n) => u.poly id) '' {u | u ∈ eqs})

def fractionTest (test : Formula K (Fin n) → Bool) (p q : FractionPair K n) : Bool :=
  test (.sub (.mul p.1 q.2) (.mul q.1 p.2))

def representsFraction (x : Fin n → F) (p : FractionPair K n) (z : F) : Prop :=
  chartExpression x p.2 ≠ 0 ∧ z = chartExpression x p.1 / chartExpression x p.2

variable (x : Fin n → F) (eqs : List (Formula K (Fin n))) (rel : relations x eqs)
  (test : Formula K (Fin n) → Bool) (correct : IdealTestCorrect eqs test)

include rel correct in
theorem idealTest_zero (p : Formula K (Fin n)) : test p = true ↔ chartExpression x p = 0 := by
  rw [correct, ← rel, RingHom.mem_ker]
  change aeval x (p.poly id) = 0 ↔ _
  rw [expression_aeval]

include rel correct in
theorem fractionTest_correct {a b : F} {p q : FractionPair K n}
    (hp : representsFraction x p a) (hq : representsFraction x q b) :
    fractionTest test p q = true ↔ a = b := by
  rw [fractionTest, idealTest_zero x eqs rel test correct, chartExpression, chartExpression,
    chartExpression, sub_eq_zero, hp.2, hq.2, div_eq_div_iff hp.1 hq.1]

def fieldEquality (code : F → FractionPair K n)
    (spec : ∀ z, representsFraction x (code z) z) : DecidableEq F :=
  fun a b => decidable_of_iff (fractionTest test (code a) (code b) = true)
    (fractionTest_correct x eqs rel test correct (spec a) (spec b))

end Q473Plus.Effect.Payload
