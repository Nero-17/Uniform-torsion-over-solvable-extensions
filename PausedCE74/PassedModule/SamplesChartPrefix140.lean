import SamplesChartChildren
import Q473SamplesStagePrefixPool
import Family90
import SearchDerived
import SearchChart

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Atlas Atlas.Query
open scoped Classical
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.samples_chart_prefix140 (s : Stage a n) (h : s.Valid)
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
    (i : Fin n) (u : Fin i.val → Fin m)
    (good : a.family.powers.good s.V points (List.ofFn (fun j => (u j).val)).reverse) :
    let cost := fun j => (FiniteProof.bound
      (readPlans (parseCode (chartCheck one solve chart))) (tag j) (trees j)).val
    m ≤ Finset.univ.sup cost ∧
    ((Finset.range m).filter (fun x => ¬ a.family.powers.good s.V points
      ((List.ofFn (fun j => (u j).val) ++ [x]).reverse))).card ≤ cost (Option.some i) := by
  refine ⟨s.samples_chart_children h avoid c one ho solve hs chart tag root trees m
    ⟨b,hb,⟨points⟩⟩, ?_⟩
  exact (familyCheckedThreshold90 (parseCode (chartCheck one solve chart))
    (chartOccurs c chart Ω) (parse_local _ _ (chart_safe c one ho solve hs chart))
    s h avoid tag root trees).1 (Option.some i) _ (s.orderedPrefixPool h points hb i u good)

#print axioms Stage.samples_chart_prefix140
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
