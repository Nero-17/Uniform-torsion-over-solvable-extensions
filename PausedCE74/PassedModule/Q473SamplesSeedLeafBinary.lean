import SamplesSeedEmitRoot
import SearchChart
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Machine
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

open Atlas Atlas.Query
theorem chart_leaf_emit {α R : Type} [DecidableEq α] [Encodable α] {p r : ℕ}
    (one : R) (solve : Query R Empty → Bool) (chart : α → Query R (Fin r ⊕ Fin p))
    (x : α) (d : ℕ) (ok : solve (fibreLeaf one (chart x) d) = true) :
    ∃ m, Derives (readPlans (parseCode (chartCheck one solve chart))) (x,m) := by
  apply emit_code (chartCheck one solve chart) x (.leaf d) 0 ok
  simp [plans, Machine.support]

theorem seed_emit_chart_leaves {K : Type} [Field K] [Encodable K] [DecidableEq K]
    {a : Ranked K} {n : ℕ} (C : SeedAtlas a n) (j : ℕ)
    (h : (seedStage a n C.D C.chart C.x j).Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ (seedStage a n C.D C.chart C.x j).V n)
    {α : Type} [DecidableEq α] [Encodable α]
    {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p r : ℕ}
    (c : R → k) (one : R) (ho : c one = 1)
    (solve : Query R Empty → Bool)
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (chart : α → Query R (Fin r ⊕ Fin p))
    (tag : Option (Fin n) → α)
    (root : ∀ i m, ((seedStage a n C.D C.chart C.x j).actualLabels h (some i)).family.occurs m →
      chartOccurs c chart Ω (tag i) m)
    (d : Option (Fin n) → ℕ)
    (ok : ∀ i, solve (fibreLeaf one (chart (tag i)) (d i)) = true) :
    ∃ trees : ∀ i, ∃ d, Derives (readPlans (parseCode (chartCheck one solve chart))) (tag i,d),
      ∀ m, a.family.occurs m →
        m ≤ Finset.univ.sup (fun i =>
          (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart))) (tag i) (trees i)).val) := by
  refine seed_emit_root C j h avoid (chartCheck one solve chart) (chartOccurs c chart Ω)
    (chart_safe c one ho solve hs chart) tag root (fun i => .leaf (d i)) (fun _ => 0) ok ?_
  intro i
  simp [plans, Machine.support]

theorem seed_emit_chart_binary {K : Type} [Field K] [Encodable K] [DecidableEq K]
    {a : Ranked K} {n : ℕ} (C : SeedAtlas a n) (j : ℕ)
    (h : (seedStage a n C.D C.chart C.x j).Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ (seedStage a n C.D C.chart C.x j).V n)
    {α : Type} [DecidableEq α] [Encodable α]
    {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p r : ℕ}
    (c : R → k) (one : R) (ho : c one = 1)
    (solve : Query R Empty → Bool)
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (chart : α → Query R (Fin r ⊕ Fin p))
    (tag : Option (Fin n) → α)
    (root : ∀ i m, ((seedStage a n C.D C.chart C.x j).actualLabels h (some i)).family.occurs m →
      chartOccurs c chart Ω (tag i) m)
    (l u : Option (Fin n) → α) (d e : Option (Fin n) → ℕ)
    (ok : ∀ i, solve (splitQuery one (chart (tag i)) (chart (l i)) (chart (u i))) = true)
    (left : ∀ i, solve (fibreLeaf one (chart (l i)) (d i)) = true)
    (right : ∀ i, solve (fibreLeaf one (chart (u i)) (e i)) = true) :
    ∃ trees : ∀ i, ∃ d, Derives (readPlans (parseCode (chartCheck one solve chart))) (tag i,d),
      ∀ m, a.family.occurs m →
        m ≤ Finset.univ.sup (fun i =>
          (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart))) (tag i) (trees i)).val) := by
  refine seed_emit_root C j h avoid (chartCheck one solve chart) (chartOccurs c chart Ω)
    (chart_safe c one ho solve hs chart) tag root (fun i => .split (l i) (u i)) (fun _ => 0) ok ?_
  intro i y hy
  have choice : y = l i ∨ y = u i := by simpa [plans, Machine.support] using hy
  rcases choice with rfl | rfl
  · exact chart_leaf_emit one solve chart _ (d i) (left i)
  · exact chart_leaf_emit one solve chart _ (e i) (right i)

#print axioms seed_emit_chart_leaves
#print axioms seed_emit_chart_binary
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
