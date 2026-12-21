import Family90
import SearchDerived
import SearchChart

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Atlas Atlas.Query
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.samples_chart_children (s : Stage a n) (h : s.Valid)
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
    (m : ℕ) (hm : a.family.occurs m) :
    m ≤ Finset.univ.sup (fun i => (FiniteProof.bound
      (readPlans (parseCode (chartCheck one solve chart))) (tag i) (trees i)).val) := by
  let cost := fun i => (FiniteProof.bound
    (readPlans (parseCode (chartCheck one solve chart))) (tag i) (trees i)).val
  have small := (familyCheckedThreshold90 (parseCode (chartCheck one solve chart))
    (chartOccurs c chart Ω) (parse_local _ _ (chart_safe c one ho solve hs chart))
    s h avoid tag root trees).2 m hm
  apply small.trans
  apply max_le
  · exact Finset.le_sup (f := cost) (Finset.mem_univ none)
  · apply Finset.sup_le
    intro j _
    exact Finset.le_sup (f := cost) (Finset.mem_univ (Option.some j))

#print axioms Stage.samples_chart_children
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

