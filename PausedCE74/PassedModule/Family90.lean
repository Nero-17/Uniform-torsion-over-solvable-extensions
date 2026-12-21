import SamplesReachablePlans53
import SamplesFibreThreshold67

namespace Q473Plus.Effect.FiniteProof
open Machine Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open Payload.GeometricFamily.Ranked.ChildTags CategoryTheory AlgebraicGeometry

theorem familyCheckedThreshold90 {α : Type} [DecidableEq α] [Encodable α]
    (parse : ℕ → Option (α × List (Strata α))) (occurs : α → ℕ → Prop)
    (safe : ∀ j a ps, parse j = some (a,ps) → ∀ k, occurs a k →
      ∃ p ∈ ps, Q473Plus.Effect.Represents (fun c m => m = 0 ∨ occurs c m) p k)
    {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (tag : Option (Fin n) → α)
    (root : ∀ i k, (s.actualLabels h (some i)).family.occurs k → occurs (tag i) k)
    (trees : ∀ i, ∃ d, Derives (readPlans parse) (tag i,d)) :
    let cost := fun i => (bound (readPlans parse) (tag i) (trees i)).val
    (∀ i k, (s.actualLabels h (some i)).family.occurs k → k ≤ cost i) ∧
    (∀ k, a.family.occurs k →
      k ≤ max (cost none) (Finset.univ.sup (fun i : Fin n => cost (some i)))) := by
  let cost := fun i => (bound (readPlans parse) (tag i) (trees i)).val
  have each : ∀ i k, (s.actualLabels h (some i)).family.occurs k → k ≤ cost i :=
    fun i k hk => checkedPlans parse occurs safe (tag i) (trees i) k (root i k hk)
  refine ⟨each, ?_⟩
  intro k hk
  obtain ⟨b,hb,⟨points⟩⟩ := hk
  exact fibreThresholdMax67 s h avoid cost each points hb

end Q473Plus.Effect.FiniteProof
