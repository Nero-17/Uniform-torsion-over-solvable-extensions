import FiberStageAllPrefixes
import SearchChart

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Atlas Atlas.Query
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

open scoped Classical
theorem Stage.samples_chart_fixed_points (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    {R k Ω α : Type} [Field k] [Field Ω] [Algebra k Ω] {p r : ℕ}
    [DecidableEq α] [Encodable α]
    (c : R → k) (one : R) (ho : c one = 1)
    (solve : Query R Empty → Bool)
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (chart : α → Query R (Fin r ⊕ Fin p))
    (tag : Option (Fin n) → α)
    (root : ∀ i m, (s.actualLabels h (some i)).family.occurs m →
      chartOccurs c chart Ω (tag i) m)
    (trees : ∀ i, ∃ d, Derives (readPlans (parseCode (chartCheck one solve chart))) (tag i,d))
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {m : ℕ}
    (points : Fin m ↪ a.family.points b) (hb : a.family.valid b)
    (large : (Finset.univ.sup (fun i : Fin n =>
      (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart))) (tag (some i)) (trees (some i))).val)) < m) :
    ∀ i ≤ n, ∀ u : Fin i → Fin m,
      ¬ a.family.powers.good s.V points (List.ofFn (fun j => (u j).val)).reverse := by
  have small : ∀ i : Fin n, ¬ (s.actualLabels h (some (some i))).family.occurs m := by
    intro i hi
    have le := checkedPlans (parseCode (chartCheck one solve chart))
      (chartOccurs c chart Ω) (parse_local _ _ (chart_safe c one ho solve hs chart))
      (tag (some i)) (trees (some i)) m (root (some i) m hi)
    exact (Nat.not_le_of_lt large) (le.trans (Finset.le_sup (f := fun j : Fin n =>
      (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart)))
        (tag (some j)) (trees (some j))).val) (Finset.mem_univ i)))
  intro i hi u
  exact s.allActualPrefixesAvoid h points hb avoid small
    (List.ofFn (fun j => (u j).val)) (by simpa using hi)

#print axioms Stage.samples_chart_fixed_points
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
