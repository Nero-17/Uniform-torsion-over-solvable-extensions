import SearchRules

namespace Q473Plus.Effect.FiniteProof
open Machine
variable {α β : Type} [DecidableEq α] [Encodable α]
variable (parse : ℕ → Option (α × List (Strata α))) (label : β → α)

theorem reachablePlans53 (r : β → β → Prop) (wf : WellFounded r)
    (step : ∀ x, ∃ j ps, parse j = some (label x, ps) ∧
      ∀ c ∈ ps.flatMap support, ∃ y, r y x ∧ label y = c)
    (x : β) : ∃ n, Derives (readPlans parse) (label x, n) := by
  refine wf.induction x ?_
  intro a ih
  obtain ⟨j, ps, ok, links⟩ := step a
  refine joinPlans parse j (label a) ps ok ?_
  intro c hc
  obtain ⟨y, hy, eq⟩ := links c hc
  rw [← eq]
  exact ih y hy

theorem reachablePlansHeight65 (height : β → ℕ)
    (step : ∀ x, ∃ j ps, parse j = some (label x, ps) ∧
      ∀ c ∈ ps.flatMap support, ∃ y, height y < height x ∧ label y = c)
    (x : β) : ∃ n, Derives (readPlans parse) (label x, n) :=
  reachablePlans53 parse label (fun y a => height y < height a) (measure height).wf step x

theorem reachablePlansBound65 (height : β → ℕ)
    (step : ∀ x, ∃ j ps, parse j = some (label x, ps) ∧
      ∀ c ∈ ps.flatMap support, ∃ y, height y < height x ∧ label y = c)
    (occurs : α → ℕ → Prop)
    (localCheck : ∀ j a ps, parse j = some (a,ps) → ∀ k, occurs a k →
      ∃ p ∈ ps, Represents (fun c m => m = 0 ∨ occurs c m) p k)
    (x : β) (k : ℕ) (hk : occurs (label x) k) :
    k ≤ (bound (readPlans parse) (label x)
      (reachablePlansHeight65 parse label height step x)).val :=
  checkedPlans parse occurs localCheck (label x)
    (reachablePlansHeight65 parse label height step x) k hk

end Q473Plus.Effect.FiniteProof
