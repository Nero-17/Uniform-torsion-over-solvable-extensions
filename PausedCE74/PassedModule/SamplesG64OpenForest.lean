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

theorem seed_chart_subpool_of_open {K : Type} [Field K] [Encodable K] [DecidableEq K]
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
      ∀ pool : Finset (Fin m), ∀ l : ℕ,
        Fintype.card (Fin l → ↥pool) ≤ (Finset.univ.sup (fun i =>
          (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart))) (tag i) (trees i)).val)) ^ l := by
  classical
  obtain ⟨trees, bound⟩ := seed_emit_finite_chart_tree C j h
    ((seedStage a n C.D C.chart C.x j).g64AvoidOfSubset sub avoid) c ho hs tag root forest
  refine ⟨trees, ?_⟩
  intro pool l
  let selected : Fin pool.card ↪ a.family.points b :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe pool)).symm.toEmbedding.trans
      ((Function.Embedding.subtype (fun x => x ∈ pool)).trans points)
  have small := bound pool.card ⟨b, hb, ⟨selected⟩⟩
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  exact Nat.pow_le_pow_left small l

#print axioms seed_chart_subpool_of_open
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
