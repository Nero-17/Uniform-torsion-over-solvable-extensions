import Q473Plus.Effect.FractionArithmetic
import Q473Plus.Effect.ChartSectionSpace
namespace Q473Plus.Effect.Payload
open Atlas
variable {K S J : Type} [Field K] [Field S] [Algebra K S] {n : ℕ}

def FractionPair.zpow (test : Formula K (Fin n) → Bool) (p : FractionPair K n) :
    ℤ → FractionPair K n
  | .ofNat k => FractionPair.pow p k
  | .negSucc k => FractionPair.inv test (FractionPair.pow p (k+1))

def chartFactorCode (test : Formula K (Fin n) → Bool) (H T : J → FractionPair K n)
    (w : ℤ × ℤ) (j : J) : FractionPair K n :=
  FractionPair.mul (FractionPair.zpow test (H j) w.1) (FractionPair.zpow test (T j) w.2)

variable {x : Fin n → S} {test : Formula K (Fin n) → Bool}

theorem FractionPair.zpow_rep {p : FractionPair K n} {a : S}
    (hz : ∀ u, test u = true ↔ chartExpression x u = 0)
    (hp : representsFraction x p a) (k : ℤ) :
    representsFraction x (FractionPair.zpow test p k) (a ^ k) := by
  cases k with
  | ofNat k =>
    rw [FractionPair.zpow, Int.ofNat_eq_natCast, zpow_natCast]
    exact FractionPair.pow_rep hp k
  | negSucc k =>
    rw [zpow_negSucc]
    exact FractionPair.inv_rep hz (FractionPair.pow_rep hp (k+1))

theorem chartFactorCode_rep {H T : J → FractionPair K n} {h t : J → Sˣ}
    (hz : ∀ u, test u = true ↔ chartExpression x u = 0)
    (hh : ∀ j, representsFraction x (H j) (h j : S))
    (ht : ∀ j, representsFraction x (T j) (t j : S)) (w : ℤ × ℤ) (j : J) :
    representsFraction x (chartFactorCode test H T w j) (chartFactor h t w j) := by
  simp only [chartFactor, Units.val_mul, Units.val_zpow_eq_zpow_val]
  exact FractionPair.mul_rep (FractionPair.zpow_rep hz (hh j) w.1)
    (FractionPair.zpow_rep hz (ht j) w.2)

end Q473Plus.Effect.Payload
