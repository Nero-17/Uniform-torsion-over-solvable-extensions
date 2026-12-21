import SamplesChartSeed
import SamplesChartPrefix140
import SamplesAllTuples109
import SamplesChartChildren
import SearchChart

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Atlas Atlas.Query
open scoped Classical
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.samples_chart_all146 (s : Stage a n) (h : s.Valid)
    (U : Set ↥(a.family.powers.W n)) (sub : s.V n ⊆ U) (excluded : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ U)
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
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} (hb : a.family.valid b) :
    let cost := fun j => (FiniteProof.bound
      (readPlans (parseCode (chartCheck one solve chart))) (tag j) (trees j)).val
    ∃ m : ℕ, ∃ e : Fin m ≃ a.family.points b,
      m ≤ Finset.univ.sup cost ∧
      (∀ i : Fin n, ∀ u : Fin i.val → a.family.points b,
        a.family.powers.good s.V e.toEmbedding (List.ofFn (fun j => (e.symm (u j)).val)).reverse →
        ((Finset.range m).filter (fun x => ¬ a.family.powers.good s.V e.toEmbedding
          ((List.ofFn (fun j => (e.symm (u j)).val) ++ [x]).reverse))).card ≤ cost (Option.some i)) ∧
      (Finset.univ.sup (fun i : Fin n => cost (Option.some i)) < m →
        (a.family.powers.basePart s.V).valid b ∧ m ≤ cost none ∧
        ∀ j ≤ n, ∀ u : Fin j → a.family.points b,
          ¬ a.family.powers.good s.V e.toEmbedding
            (List.ofFn (fun i => (e.symm (u i)).val)).reverse) := by
  intro cost
  have avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n :=
    fun z hz hit => excluded z hz (sub hit)
  have caps := (familyCheckedThreshold90 (parseCode (chartCheck one solve chart))
    (chartOccurs c chart Ω) (parse_local _ _ (chart_safe c one ho solve hs chart))
    s h avoid tag root trees).1
  obtain ⟨m,e,_,down⟩ := allTuples109 s h avoid cost caps hb
  refine ⟨m,e,s.samples_chart_seed h U sub excluded c one ho solve hs chart tag root trees
    m ⟨b,hb,⟨e.toEmbedding⟩⟩,?_,?_⟩
  · intro i u good
    exact (s.samples_chart_prefix140 h avoid c one ho solve hs chart tag root trees
      e.toEmbedding hb i (fun j => e.symm (u j)) good).2
  intro gt
  obtain ⟨valid,small,bad⟩ := down gt
  exact ⟨valid,small,fun j hj u => (bad j hj u).2⟩

#print axioms Stage.samples_chart_all146
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
