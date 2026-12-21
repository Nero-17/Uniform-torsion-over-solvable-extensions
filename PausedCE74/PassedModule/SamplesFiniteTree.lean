import SamplesSeedEmitRoot
import SearchChart

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Machine Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

variable {α R : Type} {p r : ℕ}

inductive SeedChartTree (one : R) (solve : Query R Empty → Bool)
    (chart : α → Query R (Fin r ⊕ Fin p)) : α → Prop where
  | leaf (x : α) (d : ℕ) (ok : solve (fibreLeaf one (chart x) d) = true) :
      SeedChartTree one solve chart x
  | split (x y z : α)
      (ok : solve (splitQuery one (chart x) (chart y) (chart z)) = true)
      (left : SeedChartTree one solve chart y) (right : SeedChartTree one solve chart z) :
      SeedChartTree one solve chart x

variable [DecidableEq α] [Encodable α] {one : R} {solve : Query R Empty → Bool}
    {chart : α → Query R (Fin r ⊕ Fin p)}

theorem SeedChartTree.rootCode {x : α} (tree : SeedChartTree one solve chart x) :
    ∃ u : Instruction α, chartCheck one solve chart x u 0 = true ∧
      ∀ w ∈ (plans u).flatMap Machine.support,
        ∃ m, Derives (readPlans (parseCode (chartCheck one solve chart))) (w,m) := by
  induction tree with
  | leaf x d ok =>
    refine ⟨.leaf d, ok, ?_⟩
    simp [plans, Machine.support]
  | split x y z ok left right ihLeft ihRight =>
    refine ⟨.split y z, ok, ?_⟩
    intro w hw
    have choice : w = y ∨ w = z := by simpa [plans, Machine.support] using hw
    rcases choice with rfl | rfl
    · obtain ⟨u, yes, below⟩ := ihLeft
      exact emit_code (chartCheck one solve chart) _ u 0 yes below
    · obtain ⟨u, yes, below⟩ := ihRight
      exact emit_code (chartCheck one solve chart) _ u 0 yes below

theorem SeedChartTree.derives {x : α} (tree : SeedChartTree one solve chart x) :
    ∃ m, Derives (readPlans (parseCode (chartCheck one solve chart))) (x,m) := by
  obtain ⟨u, yes, below⟩ := tree.rootCode
  exact emit_code (chartCheck one solve chart) x u 0 yes below

theorem seed_emit_finite_chart_tree {K : Type} [Field K] [Encodable K] [DecidableEq K]
    {a : Ranked K} {n : ℕ} (C : SeedAtlas a n) (j : ℕ)
    (h : (seedStage a n C.D C.chart C.x j).Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ (seedStage a n C.D C.chart C.x j).V n)
    {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (c : R → k) (ho : c one = 1)
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (tag : Option (Fin n) → α)
    (root : ∀ i m, ((seedStage a n C.D C.chart C.x j).actualLabels h (some i)).family.occurs m →
      chartOccurs c chart Ω (tag i) m)
    (forest : ∀ i, SeedChartTree one solve chart (tag i)) :
    ∃ trees : ∀ i, ∃ d, Derives (readPlans (parseCode (chartCheck one solve chart))) (tag i,d),
      ∀ m, a.family.occurs m →
        m ≤ Finset.univ.sup (fun i =>
          (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart))) (tag i) (trees i)).val) := by
  classical
  exact seed_emit_root C j h avoid (chartCheck one solve chart) (chartOccurs c chart Ω)
    (chart_safe c one ho solve hs chart) tag root
    (fun i => Classical.choose (forest i).rootCode) (fun _ => 0)
    (fun i => (Classical.choose_spec (forest i).rootCode).1)
    (fun i => (Classical.choose_spec (forest i).rootCode).2)

#print axioms SeedChartTree.rootCode
#print axioms SeedChartTree.derives
#print axioms seed_emit_finite_chart_tree
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
