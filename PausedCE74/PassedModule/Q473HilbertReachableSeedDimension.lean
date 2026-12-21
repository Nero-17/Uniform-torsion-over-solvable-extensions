import Q473HilbertReachableSeedEmit
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Machine Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

variable {α R : Type} {p r : ℕ}

variable [DecidableEq α] [Encodable α] {one : R} {solve : Query R Empty → Bool}
    {chart : α → Query R (Fin r ⊕ Fin p)}

theorem reachableSeedDimension473 {K : Type} [Field K] [Encodable K] [DecidableEq K]
    {a : Ranked K} {n : ℕ} (C : SeedAtlas a n) (j : ℕ)
    (h : (seedStage a n C.D C.chart C.x j).Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ (seedStage a n C.D C.chart C.x j).V n)
    {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (c : R → k) (ho : c one = 1)
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (tag : Option (Fin n) → α)
    (root : ∀ i m, ((seedStage a n C.D C.chart C.x j).actualLabels h (Option.some i)).family.occurs m →
      chartOccurs c chart Ω (tag i) m)
    (dimension : α → ℕ)
    (reach : α → Prop) (roots : ∀ i, reach (tag i))
    (children : α → Finset α)
    (closed : ∀ x, reach x → ∀ y ∈ children x, reach y)
    (drop : ∀ x, reach x → ∀ y ∈ children x, dimension y < dimension x)
    (check : ∀ x, reach x →
      (∃ d, solve (fibreLeaf one (chart x) d) = true) ∨
      ∃ y ∈ children x, ∃ z ∈ children x,
        solve (splitQuery one (chart x) (chart y) (chart z)) = true) :
    ∃ trees : ∀ i, ∃ d, Derives (readPlans (parseCode (chartCheck one solve chart))) (tag i,d),
      ∀ m, a.family.occurs m →
        m ≤ Finset.univ.sup (fun i =>
          (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart))) (tag i) (trees i)).val) := by
  exact reachableSeedEmit473 C j h avoid c ho hs tag root (_root_.measure dimension).wf reach
    roots children closed drop check

#print axioms reachableSeedDimension473
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
