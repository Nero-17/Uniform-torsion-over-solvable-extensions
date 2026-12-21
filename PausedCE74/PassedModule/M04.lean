import L04
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Machine Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

variable {α R : Type} {p r : ℕ}

variable [DecidableEq α] [Encodable α] {one : R} {solve : Query R Empty → Bool}
    {chart : α → Query R (Fin r ⊕ Fin p)}

theorem m04_classified_pool_and_children {K : Type} [Field K] [Encodable K] [DecidableEq K]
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
    (node : Type) (label : node → α) (height : node → ℕ)
    (roots : ∀ e, ∃ a, label a = tag e)
    (classify : ∀ a : node,
      (∃ d, Atlas.Query.holds c (fibreLeaf one (chart (label a)) d) (Empty.elim : Empty → Ω)) ∨
      ∃ l u : node, height l < height a ∧ height u < height a ∧
        ∀ (x : Fin p → Ω) (w : Fin r → Ω),
          Atlas.Query.holds c (chart (label a)) (Sum.elim w x) →
          Atlas.Query.holds c (chart (label l)) (Sum.elim w x) ∨
          Atlas.Query.holds c (chart (label u)) (Sum.elim w x))
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {m : ℕ}
    (points : Fin m ↪ a.family.points b) (hb : a.family.valid b) :
    ∃ trees : ∀ i, ∃ d, Derives (readPlans (parseCode (chartCheck one solve chart))) (tag i,d),
      (∀ e m, ((seedStage a n C.D C.chart C.x j).actualLabels h (some e)).family.occurs m →
        m ≤ (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart)))
          (tag e) (trees e)).val) ∧
      ∀ pool : Finset (Fin m), ∀ l : ℕ,
        Fintype.card (Fin l → ↥pool) ≤ (Finset.univ.sup (fun i =>
          (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart))) (tag i) (trees i)).val)) ^ l := by
  have trees : ∀ d : ℕ, ∀ a : node, height a < d → SeedChartTree one solve chart (label a) := by
    intro d
    induction d with
    | zero =>
      intro a ha
      exact False.elim (Nat.not_lt_zero _ ha)
    | succ d ih =>
      intro a ha
      rcases classify a with ⟨degree, leaf⟩ | ⟨l,u,hl,hu,cover⟩
      · exact .leaf (label a) degree ((hs _).mpr leaf)
      · exact .split (label a) (label l) (label u)
          ((hs _).mpr ((splitQuery_spec c one ho (chart (label a)) (chart (label l))
            (chart (label u))).mpr cover))
          (ih l (lt_of_lt_of_le hl (Nat.le_of_lt_succ ha)))
          (ih u (lt_of_lt_of_le hu (Nat.le_of_lt_succ ha)))
  have forest : ∀ e, SeedChartTree one solve chart (tag e) := by
    intro e
    obtain ⟨a,ha⟩ := roots e
    rw [← ha]
    exact trees _ a (Nat.lt_succ_self _)
  exact l04_open_pool_and_children C j h sub avoid c ho hs tag root forest points hb

#print axioms m04_classified_pool_and_children
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
