import Family90
import SamplesReachablePlans65
import SearchChart
import SearchDerived

namespace Q473Plus.Effect.FiniteProof
open Machine Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open Payload.GeometricFamily.Ranked.ChildTags CategoryTheory AlgebraicGeometry Atlas Atlas.Query

theorem familyChartForest91 {α β R k Ω : Type} [DecidableEq α] [Encodable α]
    [Field k] [Field Ω] [Algebra k Ω] {p r : ℕ}
    (c : R → k) (one : R) (ho : c one = 1)
    (solve : Query R Empty → Bool)
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (chart : α → Query R (Fin r ⊕ Fin p))
    {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (label : β → α) (rel : β → β → Prop) (wf : WellFounded rel)
    (step : ∀ x, ∃ j ps, parseCode (chartCheck one solve chart) j = some (label x, ps) ∧
      ∀ child ∈ ps.flatMap support, ∃ y, rel y x ∧ label y = child)
    (node : Option (Fin n) → β)
    (coords : ∀ i, ∀ b : Spec (CommRingCat.of K) ⟶ (s.actualLabels h (some i)).family.B,
      (s.actualLabels h (some i)).family.valid b →
      ∃ x : Fin p → Ω, ∃ v : (s.actualLabels h (some i)).family.points b ↪ (Fin r → Ω),
        ∀ y, Atlas.Query.holds c (chart (label (node i))) (Sum.elim (v y) x)) :
    ∃ trees : ∀ i, ∃ d, Derives (readPlans (parseCode (chartCheck one solve chart)))
        (label (node i), d),
      let cost := fun i => (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart)))
        (label (node i)) (trees i)).val
      (∀ i m, (s.actualLabels h (some i)).family.occurs m → m ≤ cost i) ∧
      (∀ m, a.family.occurs m →
        m ≤ max (cost none) (Finset.univ.sup (fun i : Fin n => cost (some i)))) := by
  have root : ∀ i m, (s.actualLabels h (some i)).family.occurs m →
      chartOccurs c chart Ω (label (node i)) m := by
    intro i m hm
    obtain ⟨b,hb,⟨points⟩⟩ := hm
    obtain ⟨x,v,hit⟩ := coords i b hb
    exact ⟨x, (fun j => v (points j)), v.injective.comp points.injective,
      fun j => hit (points j)⟩
  let trees := fun i => reachableNodePlans65 (parseCode (chartCheck one solve chart))
    label rel wf step (node i)
  refine ⟨trees, ?_⟩
  exact familyCheckedThreshold90 (parseCode (chartCheck one solve chart))
    (chartOccurs c chart Ω) (parse_local _ _ (chart_safe c one ho solve hs chart))
    s h avoid (fun i => label (node i)) root trees

end Q473Plus.Effect.FiniteProof

