import Q473SamplesSeedChartOrderedCount
import Q473SamplesSeedChartWhole
import Q473SamplesSeedChartCard
import Q473SamplesSeedChartStop
import SamplesEmptyPrefixActualBase
import SamplesPrefixStop
import Q473SamplesSeedChartBase
import Q473SamplesSeedPrefixes
import SamplesChartBaseDescent
import FiberStageAllPrefixes
import PositiveSeed
import Q473Plus.Effect.SeedAvoid
import Q473Plus.Effect.FixedPower
import Q473Plus.Effect.RealizedTarget
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open scoped Classical
open FiniteProof CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

set_option maxHeartbeats 1800000 in
theorem positive_seed_chart_realized_pool (C : SeedAtlas a n)
    {L I : Type} [Field L] [NumberField L] [DecidableEq L] [Fintype I]
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {Y T : Scheme.{0}} [IsIntegral T]
    (j : Y ⟶ pullback (a.family.powers.q n ≫ a.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : p ≫ t = j ≫ pullback.snd _ f)
    (g : T ⟶ projective I) [IsProper t] [Smooth t] [IsClosedImmersion (prod.lift t g)]
    (empty : emptyLogReference t) (solvers : primeSolverReference)
    (citations : SchemeCitations) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim T = dim)
    (general : ∃ D, fixedCanonical t D ∧ ratioDimension t D = dim)
    (ext : NormalizedExtension) :

    ExactAnswer t solvers (fun Z =>
      let U := pullback.fst (a.family.powers.q n ≫ a.family.t) f '' (j '' (p ⁻¹' Zᶜ))
      IsOpen U ∧ U.Nonempty ∧
    ∃ i, seedValid C.x C.E C.rel i = true ∧
      let s := seedStage a n C.D C.chart C.x i
      ∃ h : s.Valid, s.V n ⊆ U ∧
        (∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
          z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ s.V n) ∧
        ∀ {R k Ω α : Type} [Field k] [Field Ω] [Algebra k Ω] {p r : ℕ}
    [DecidableEq α] [Encodable α]
    (c : R → k) (one : R) (ho : c one = 1)
    (solve : Query R Empty → Bool)
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (chart : α → Query R (Fin r ⊕ Fin p))
    (tag : Option (Fin n) → α)
    (realize : ∀ e, ∀ b : Spec (CommRingCat.of K) ⟶ (s.actualLabels h (some e)).family.B,
      (s.actualLabels h (some e)).family.valid b → ∀ m : ℕ,
      (Fin m ↪ (s.actualLabels h (some e)).family.points b) → chartOccurs c chart Ω (tag e) m)
    (trees : ∀ e, ∃ d, Derives (readPlans (parseCode (chartCheck one solve chart))) (tag e,d))
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} (hb : a.family.valid b),
    Finite (a.family.points b) ∧
    ∃ e : Option (Fin n),
      (s.actualLabels h (some e)).family.occurs (Nat.card (a.family.points b)) ∧
      chartOccurs c chart Ω (tag e) (Nat.card (a.family.points b)) ∧
      ∀ l : ℕ, Nat.card (Fin l → a.family.points b) = Nat.card (a.family.points b) ^ l ∧
        Nat.card (Fin l → a.family.points b) ≤
          (Finset.univ.sup (fun j : Option (Fin n) =>
            (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart)))
              (tag j) (trees j)).val)) ^ l) := by
  obtain ⟨R₀,ring,dom,alg,c₀,imm,r₀,base,op,ne,i,test,h,sub,avoid,desc⟩ :=
    positive_seed_chart_ordered_count C f j p t compat g empty solvers citations hd dimension general ext
  refine ⟨R₀,ring,dom,alg,c₀,imm,r₀,base,op,ne,i,test,h,sub,avoid,?_⟩
  intro R k Ω α fieldK fieldΩ algΩ p₀ r dec enc c one ho solve hs chart tag realize trees b hb
  let s := seedStage a n C.D C.chart C.x i
  have root : ∀ e m, (s.actualLabels h (some e)).family.occurs m → chartOccurs c chart Ω (tag e) m := by
    rintro e m ⟨b₀,hb₀,⟨points⟩⟩
    exact realize e b₀ hb₀ m points
  obtain ⟨finite,e,occ,_,counts⟩ := desc c one ho solve hs chart tag root trees hb
  have hit := root e _ occ
  have bd := checkedPlans (parseCode (chartCheck one solve chart))
    (chartOccurs c chart Ω) (parse_local _ _ (chart_safe c one ho solve hs chart))
    (tag e) (trees e) (Nat.card (a.family.points b)) hit
  let cost := fun j : Option (Fin n) =>
    (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart))) (tag j) (trees j)).val
  refine ⟨finite,e,occ,hit,?_⟩
  intro l
  exact ⟨(counts l).1, (counts l).1.le.trans
    (Nat.pow_le_pow_left (bd.trans (Finset.le_sup (f := cost) (Finset.mem_univ e))) l)⟩

#print axioms positive_seed_chart_realized_pool
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
