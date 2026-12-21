import K04
import SamplesG64OpenForest
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Machine Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

variable {α R : Type} {p r : ℕ}

variable [DecidableEq α] [Encodable α] {one : R} {solve : Query R Empty → Bool}
    {chart : α → Query R (Fin r ⊕ Fin p)}

theorem l04_open_pool_and_children {K : Type} [Field K] [Encodable K] [DecidableEq K]
    {a : Ranked K} {n : ℕ} (C : SeedAtlas a n) (j : ℕ)
    (h : (seedStage a n C.D C.chart C.x j).Valid)
    {U : Set (a.family.powers.W n)} (sub : (seedStage a n C.D C.chart C.x j).V n ⊆ U)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ U)
    {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (c : R → k) (ho : c one = 1)
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (tag : Option (Fin n) → α)
    (root : ∀ i m, ((seedStage a n C.D C.chart C.x j).actualLabels h (some i)).family.occurs m →
      chartOccurs c chart Ω (tag i) m)
    (forest : ∀ i, SeedChartTree one solve chart (tag i))
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {m : ℕ}
    (points : Fin m ↪ a.family.points b) (hb : a.family.valid b) :
    ∃ trees : ∀ i, ∃ d, Derives (readPlans (parseCode (chartCheck one solve chart))) (tag i,d),
      (∀ e m, ((seedStage a n C.D C.chart C.x j).actualLabels h (some e)).family.occurs m →
        m ≤ (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart)))
          (tag e) (trees e)).val) ∧
      ∀ pool : Finset (Fin m), ∀ l : ℕ,
        Fintype.card (Fin l → ↥pool) ≤ (Finset.univ.sup (fun i =>
          (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart))) (tag i) (trees i)).val)) ^ l := by
  obtain ⟨parsed, poolBound⟩ :=
    seed_chart_subpool_of_open C j h sub avoid c ho hs tag root forest points hb
  obtain ⟨trees, checked⟩ :=
    k04_checked_labels (chartCheck one solve chart) (chartOccurs c chart Ω)
      (chart_safe c one ho solve hs chart) tag (parsed none) (fun i => parsed (some i))
  refine ⟨trees, ?_, ?_⟩
  · intro e count hit
    exact checked e count (root e count hit)
  · have same : trees = parsed := Subsingleton.elim _ _
    rw [same]
    exact poolBound

#print axioms l04_open_pool_and_children
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
