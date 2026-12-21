import SearchSplit19List
import SearchRules

namespace Q473Plus.Effect.FiniteProof
open Machine

theorem split19_checked_bound_K06 {α : Type} [Encodable α] [DecidableEq α]
    (verify : α → Instruction α → ℕ → Bool) (label : List α → α)
    (ticket : α → α → α → ℕ) (xs : List α)
    (ok : split19Labels label
      (fun p a b => verify p (.split a b) (ticket p a b)) xs = true)
    (leaves : ∀ a ∈ xs, ∃ n, Derives (readPlans (parseCode verify)) (a,n))
    (empty : ∃ n, Derives (readPlans (parseCode verify)) (label [],n))
    (occurs : α → ℕ → Prop)
    (localCheck : ∀ j a ps, parseCode verify j = some (a,ps) →
      ∀ k, occurs a k → ∃ p ∈ ps, Represents (fun c m => m = 0 ∨ occurs c m) p k) :
    ∀ k, occurs (label xs) k →
      k ≤ (bound (readPlans (parseCode verify)) (label xs)
        (split19Emit verify label ticket xs ok leaves empty)).val := by
  exact checkedPlans (parse := parseCode verify) occurs localCheck (label xs)
    (split19Emit verify label ticket xs ok leaves empty)

end Q473Plus.Effect.FiniteProof
