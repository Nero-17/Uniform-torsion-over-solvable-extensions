import SamplesChartChildren
import SearchChart

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Atlas Atlas.Query
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.a09_field_seed (s : Stage a n) (h : s.Valid)
    (U : Set ↥(a.family.powers.W n)) (sub : s.V n ⊆ U) (excluded : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ U)
    {k Ω α : Type} [Field k] [Field Ω] [Algebra k Ω] {p r : ℕ}
    [DecidableEq α] [Encodable α]

    (solve : Query k Empty → Bool)
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds (id : k → k) q (Empty.elim : Empty → Ω))
    (chart : α → Query k (Fin r ⊕ Fin p))
    (tag : Option (Fin n) → α)
    (root : ∀ i m, (s.actualLabels h (some i)).family.occurs m →
      chartOccurs (id : k → k) chart Ω (tag i) m)
    (trees : ∀ i, ∃ d, Derives (readPlans (parseCode (chartCheck (1 : k) solve chart))) (tag i,d))
    (m : ℕ) (hm : a.family.occurs m) :
    m ≤ Finset.univ.sup (fun i => (FiniteProof.bound
      (readPlans (parseCode (chartCheck (1 : k) solve chart))) (tag i) (trees i)).val) := by
  exact s.samples_chart_children h (fun z hz hmem => excluded z hz (sub hmem))
    (id : k → k) 1 rfl solve hs chart tag root trees m hm

#print axioms Stage.a09_field_seed
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags


