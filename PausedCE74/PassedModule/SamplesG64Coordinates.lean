import SamplesG64OpenForest
import G64Avoid
import SamplesFiniteTree
import SamplesSeedEmitRoot
import SearchChart

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Machine Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

variable {α R : Type} {p r : ℕ}

variable [DecidableEq α] [Encodable α] {one : R} {solve : Query R Empty → Bool}
    {chart : α → Query R (Fin r ⊕ Fin p)}

theorem seed_chart_subpool_coordinates {K : Type} [Field K] [Encodable K] [DecidableEq K]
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
    (coordinates : ∀ e : Option (Fin n),
      let family := ((seedStage a n C.D C.chart C.x j).actualLabels h (Option.some e)).family
      ∀ base : Spec (CommRingCat.of K) ⟶ family.B, family.valid base →
        ∃ (x : Fin p → Ω) (v : family.points base → Fin r → Ω),
          (∀ y z, (∀ i, v y i = v z i) → y = z) ∧
          ∀ y, Atlas.Query.holds c (chart (tag e)) (Sum.elim (v y) x))
    (forest : ∀ i, SeedChartTree one solve chart (tag i))
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {m : ℕ}
    (points : Fin m ↪ a.family.points b) (hb : a.family.valid b) :
    ∃ trees : ∀ i, ∃ d, Derives (readPlans (parseCode (chartCheck one solve chart))) (tag i,d),
      ∀ pool : Finset (Fin m), ∀ l : ℕ,
        Fintype.card (Fin l → ↥pool) ≤ (Finset.univ.sup (fun i =>
          (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart))) (tag i) (trees i)).val)) ^ l := by
  classical
  have root : ∀ e m, ((seedStage a n C.D C.chart C.x j).actualLabels h (Option.some e)).family.occurs m →
      chartOccurs c chart Ω (tag e) m := by
    rintro e d ⟨base, valid, ⟨samples⟩⟩
    obtain ⟨x, v, separate, hit⟩ := coordinates e base valid
    refine ⟨x, fun i => v (samples i), ?_, fun i => hit (samples i)⟩
    intro i j equal
    exact samples.injective (separate _ _ (fun k => congrFun equal k))
  exact seed_chart_subpool_of_open C j h sub avoid c ho hs tag root forest points hb

#print axioms seed_chart_subpool_coordinates
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
