import SearchEffective23Field
import Q473Plus.Effect.FieldFractionTest
namespace Q473Plus.Effect.FiniteProof
open Payload Atlas

def coordinateCross23 {m : ℕ} (table : Fin m → Fin m → Fin m → ℚ)
    (a b c d : Fin m → ℚ) : Bool :=
  decide (multiplyCoordinates table a d = multiplyCoordinates table c b)

theorem coordinateCross23_correct {L : Type} [Field L] [Algebra ℚ L] {m n : ℕ}
    (basis : Module.Basis (Fin m) ℚ L)
    (table : Fin m → Fin m → Fin m → ℚ)
    (ht : ∀ i j, table i j = basis.equivFun (basis i * basis j))
    (x : Fin n → L) (test : Formula ℚ (Fin n) → Bool)
    (hz : ∀ f, test f = true ↔ chartExpression x f = 0)
    (p q : FractionPair ℚ n) :
    coordinateCross23 table (basis.equivFun (chartExpression x p.1))
      (basis.equivFun (chartExpression x p.2)) (basis.equivFun (chartExpression x q.1))
      (basis.equivFun (chartExpression x q.2)) = fractionTest test p q := by
  apply Bool.eq_iff_iff.mpr
  rw [coordinateCross23, decide_eq_true_eq, fractionTest, hz, chartExpression,
    chartExpression, chartExpression, sub_eq_zero]
  rw [← basis.equivFun.symm.injective.eq_iff, multiplyCoordinates_correct basis table ht,
    multiplyCoordinates_correct basis table ht]
  simp

#print axioms coordinateCross23_correct
end Q473Plus.Effect.FiniteProof
