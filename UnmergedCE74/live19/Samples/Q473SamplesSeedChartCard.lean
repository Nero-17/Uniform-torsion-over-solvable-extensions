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
theorem positive_seed_chart_card (C : SeedAtlas a n)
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
    (root : ∀ i m, (s.actualLabels h (some i)).family.occurs m →
      chartOccurs c chart Ω (tag i) m)
    (trees : ∀ i, ∃ d, Derives (readPlans (parseCode (chartCheck one solve chart))) (tag i,d))
    {b : Spec (CommRingCat.of K) ⟶ a.family.B}
    (S : Set (a.family.points b)), S.Finite → a.family.valid b →
    ∃ e : Option (Fin n), (s.actualLabels h (some e)).family.occurs (Nat.card ↥S) ∧
      Nat.card ↥S ≤ (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart)))
        (tag e) (trees e)).val) := by
  obtain ⟨R₀,ring,dom,alg,c₀,imm,r₀,base,op,ne,i,test,h,sub,avoid,desc⟩ :=
    positive_seed_chart_stop C f j p t compat g empty solvers citations hd dimension general ext
  refine ⟨R₀,ring,dom,alg,c₀,imm,r₀,base,op,ne,i,test,h,sub,avoid,?_⟩
  intro R k Ω α fieldK fieldΩ algΩ p₀ r dec enc c one ho solve hs chart tag root trees b S fin hb
  let s := seedStage a n C.D C.chart C.x i
  letI : Fintype ↥S := fin.fintype
  let enumerate : ↥S ≃ Fin (Nat.card ↥S) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.equivFin ↥S
  let points : Fin (Nat.card ↥S) ↪ a.family.points b :=
    enumerate.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  by_cases good : a.family.powers.good s.V points []
  · obtain ⟨ys,hi,_,_,_,occ,bd⟩ :=
      (desc c one ho solve hs chart tag root trees points hb).1 [] (Nat.zero_le n) good
    exact ⟨some ⟨ys.length,hi⟩,occ,bd⟩
  · obtain ⟨_,occ⟩ := s.emptyPrefix_actualBase h hb points good
    refine ⟨none,occ,?_⟩
    exact checkedPlans (parseCode (chartCheck one solve chart))
      (chartOccurs c chart Ω) (parse_local _ _ (chart_safe c one ho solve hs chart))
      (tag none) (trees none) (Nat.card ↥S) (root none _ occ)

#print axioms positive_seed_chart_card
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
