import SearchRules
import FiberStageFullPool
namespace Q473Plus.Effect.FiniteProof
open Machine Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open Payload.GeometricFamily.Ranked.ChildTags CategoryTheory AlgebraicGeometry

theorem reachablePlans53 {α : Type} [DecidableEq α] [Encodable α]
    (parse : ℕ → Option (α × List (Strata α)))
    (reachable : α → Prop) (height : α → ℕ)
    (step : ∀ x, reachable x → ∃ j ps, parse j = some (x, ps) ∧
      ∀ y ∈ ps.flatMap support, reachable y ∧ height y < height x) :
    ∀ x, reachable x → ∃ d, Derives (readPlans parse) (x,d) := by
  suffices aux : ∀ k : ℕ, ∀ x, reachable x → height x < k →
      ∃ d, Derives (readPlans parse) (x,d) from
    fun x hx => aux _ x hx (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero =>
    intro x _ h
    exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    intro x hx h
    obtain ⟨j,ps,ok,children⟩ := step x hx
    apply joinPlans parse j x ps ok
    intro y hy
    obtain ⟨live,drop⟩ := children y hy
    exact ih y live (lt_of_lt_of_le drop (Nat.le_of_lt_succ h))

theorem reachablePrefixPool53 {α : Type} [DecidableEq α] [Encodable α]
    (parse : ℕ → Option (α × List (Strata α)))
    (reachable : α → Prop) (height : α → ℕ)
    (step : ∀ x, reachable x → ∃ j ps, parse j = some (x, ps) ∧
      ∀ y ∈ ps.flatMap support, reachable y ∧ height y < height x)
    (occurs : α → ℕ → Prop)
    (safe : ∀ j a ps, parse j = some (a,ps) → ∀ k, occurs a k →
      ∃ p ∈ ps, Q473Plus.Effect.Represents (fun c m => m = 0 ∨ occurs c m) p k)
    {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    (tag : Fin n → α) (live : ∀ i, reachable (tag i))
    (root : ∀ i k, (s.actualLabels h (some (some i))).family.occurs k → occurs (tag i) k) :
    ∃ trees : ∀ i, ∃ d, Derives (readPlans parse) (tag i,d),
    ∀ {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
      (points : Fin k ↪ a.family.points b), a.family.valid b →
      ∀ (xs : List ℕ) (hi : xs.length < n),
        (FiniteProof.bound (readPlans parse) (tag ⟨xs.length,hi⟩) (trees ⟨xs.length,hi⟩)).val < k →
        (∀ x : Fin k, ¬ a.family.powers.good s.V points (x.val :: xs.reverse)) →
        ¬ a.family.powers.good s.V points xs.reverse := by
  let trees := fun i => reachablePlans53 parse reachable height step (tag i) (live i)
  refine ⟨trees,?_⟩
  intro b k points hb xs hi large blocked good
  obtain ⟨full,_,actual,_⟩ := s.fullBadPoolActual h points hb xs hi good
  let i : Fin n := ⟨xs.length,hi⟩
  exact (not_le_of_gt large) (checkedPlans parse occurs safe (tag i) (trees i) k
    (root i k (actual (full.mpr blocked))))

#print axioms reachablePlans53
#print axioms reachablePrefixPool53
end Q473Plus.Effect.FiniteProof
