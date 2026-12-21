import SamplesFiniteTree

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open FiniteProof Machine Atlas Atlas.Query
variable {α R : Type} [DecidableEq α] [Encodable α] {p r : ℕ}
    {one : R} {solve : Query R Empty → Bool}
    {chart : α → Query R (Fin r ⊕ Fin p)}
    {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem SeedChartTree.checkedRoot {x : α} (tree : SeedChartTree one solve chart x)
    (c : R → k) (ho : c one = 1)
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (m : ℕ) (occ : chartOccurs c chart Ω x m) :
    m ≤ (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart))) x tree.derives).val := by
  exact checkedPlans (parseCode (chartCheck one solve chart)) (chartOccurs c chart Ω)
    (parse_local _ _ (chart_safe c one ho solve hs chart)) x tree.derives m occ

theorem chart_split_actual_sup {n : ℕ}
    (c : R → k) (ho : c one = 1)
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (tag l u : Option (Fin n) → α)
    (cover : ∀ i, Atlas.Query.holds c
      (splitQuery one (chart (tag i)) (chart (l i)) (chart (u i))) (Empty.elim : Empty → Ω))
    (left : ∀ i, SeedChartTree one solve chart (l i))
    (right : ∀ i, SeedChartTree one solve chart (u i))
    (e : Option (Fin n)) (m : ℕ) (occ : chartOccurs c chart Ω (tag e) m) :
    let forest : ∀ i, SeedChartTree one solve chart (tag i) := fun i =>
      .split (tag i) (l i) (u i) ((hs _).mpr (cover i)) (left i) (right i)
    m ≤ Finset.univ.sup (fun i =>
      (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart))) (tag i)
        (forest i).derives).val) := by
  intro forest
  exact le_trans ((forest e).checkedRoot c ho hs m occ)
    (Finset.le_sup (f := fun i =>
      (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart))) (tag i)
        (forest i).derives).val) (Finset.mem_univ e))

#print axioms SeedChartTree.checkedRoot
#print axioms chart_split_actual_sup
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
