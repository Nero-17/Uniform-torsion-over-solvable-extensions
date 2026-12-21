import SearchRules
import SamplesSearchChildren

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Machine
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.checkedPlanChildren (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    {α : Type} [DecidableEq α] [Encodable α]
    (family : α → GeometricFamily K)
    (tag : Option (Fin n) → α)
    (realized : ∀ i, family (tag i) = (s.branch h i).val.family)
    (parse : ℕ → Option (α × List (Strata α)))
    (localCheck : ∀ j b ps, parse j = some (b,ps) → ∀ k, (family b).occurs k →
      ∃ p ∈ ps, Q473Plus.Effect.Represents (fun c m => m = 0 ∨ (family c).occurs m) p k)
    (cert : ∀ i, ∃ d, Derives (readPlans parse) (tag i,d))
    (m : ℕ) (hm : a.family.occurs m) :
    m ≤ Finset.univ.sup (fun i => (bound (readPlans parse) (tag i) (cert i)).val) := by
  refine s.search_children_bound h avoid
    (fun i => (bound (readPlans parse) (tag i) (cert i)).val) ?_ m hm
  intro i k hk
  apply checkedPlans parse (fun c => (family c).occurs) localCheck (tag i) (cert i) k
  rw [realized i]
  exact hk

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
