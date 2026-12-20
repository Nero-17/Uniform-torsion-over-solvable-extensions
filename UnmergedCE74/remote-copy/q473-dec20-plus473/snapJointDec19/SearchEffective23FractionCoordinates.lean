import SearchEffective23Cross
import SearchEffective23Sum
namespace Q473Plus.Effect.FiniteProof.RationalCode
open Payload Atlas

def crossRows (n : ℕ) (table : ℕ → ℕ → ℕ → Code)
    (a b c d : ℕ → Code) : Bool :=
  decide (∀ k : Fin n, value (weighted a d (fun i j => table i j k.val) n) =
    value (weighted c b (fun i j => table i j k.val) n))

theorem crossRows_spec {L : Type} [Field L] [Algebra ℚ L] {m n : ℕ}
    (basis : Module.Basis (Fin m) ℚ L) (table : ℕ → ℕ → ℕ → Code)
    (ht : ∀ i j : Fin m, (fun k : Fin m => value (table i.val j.val k.val)) =
      basis.equivFun (basis i * basis j))
    (x : Fin n → L) (test : Formula ℚ (Fin n) → Bool)
    (hz : ∀ f, test f = true ↔ chartExpression x f = 0)
    (rows : Formula ℚ (Fin n) → ℕ → Code)
    (hr : ∀ f, (fun i : Fin m => value (rows f i.val)) = basis.equivFun (chartExpression x f))
    (p q : FractionPair ℚ n) :
    crossRows m table (rows p.1) (rows p.2) (rows q.1) (rows q.2) =
      fractionTest test p q := by
  let T := fun i j k : Fin m => value (table i.val j.val k.val)
  rw [← coordinateCross23_correct basis T ht x test hz p q]
  apply Bool.eq_iff_iff.mpr
  rw [crossRows, coordinateCross23, decide_eq_true_eq, decide_eq_true_eq, funext_iff]
  apply forall_congr'
  intro k
  rw [weighted_decode, weighted_decode, hr, hr, hr, hr]

#print axioms crossRows_spec
end Q473Plus.Effect.FiniteProof.RationalCode
