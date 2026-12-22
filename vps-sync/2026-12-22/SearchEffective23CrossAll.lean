import SearchEffective23CrossItem
import SearchEffective23SectionSum
namespace Q473Plus.Effect.FiniteProof.RationalCode
open Payload Atlas Payload.FractionPair
variable {L J : Type} [Field L] [Algebra ℚ L] [Fintype J] {m n l r : ℕ}
  (R : CrossItem23 m) (basis : Module.Basis (Fin m) ℚ L) (v : Fin n → L)
  (test : Formula ℚ (Fin n) → Bool)
  (e b c : ℕ → ℕ → ℕ) (X : Fin l → FractionPair ℚ n)
  (z : ℕ → ℕ → FractionPair ℚ n) (Y : ℕ → ℕ → J → FractionPair ℚ n)
  (U : ∀ x y, Fin l × (J × Fin l) → (Fin (e x y) → Fin (b x y+c x y) → Fin l) → ℚ)

set_option maxHeartbeats 1800000 in
theorem sectionCrossAll23
    (num : Fin r ≃ Fin l × (J × Fin l))
    (code : ℕ × ℕ → ℕ) (hc : Computable code)
    (ht : ∀ i j : Fin m, (fun k : Fin m => value (R.table i.val j.val k.val)) =
      basis.equivFun (basis i * basis j))
    (hz : ∀ f, test f = true ↔ chartExpression v f = 0)
    (rep : ∀ x y (i : Fin r), let t := num i
      R.rep basis v (code (x,y)) i.val
        (sumCode fun w => FractionPair.mul (FractionPair.coeff (U x y t w))
          (prodCode fun k => prodCode fun u => X (w k u)))
        (FractionPair.mul (z x y) (FractionPair.mul (X t.1)
          (FractionPair.pow (FractionPair.mul (Y x y t.2.1) (FractionPair.pow (X t.2.2) (c x y))) (e x y))))) :
    Computable₂ (fun x y => sectionSumCheck test (e x y) (b x y) (c x y) X
      (z x y) (Y x y) (U x y)) := by
  apply sectionSumIndexed23 test e b c X z Y U num code hc R.run R.run_computable
  intro x y i
  exact R.correct basis v ht test hz _ _ _ _ (rep x y i)

#print axioms sectionCrossAll23
end Q473Plus.Effect.FiniteProof.RationalCode
