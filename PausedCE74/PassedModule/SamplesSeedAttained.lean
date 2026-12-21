import SamplesSeedRankExact
import AtlasStrat22Rank
import SamplesSeedRankParent
import Q473SamplesSeedSameBase
import Q473SamplesSeedPrefixes
import SamplesEmptyPrefixActualBase
import PositiveSeed
import Q473Plus.Effect.SeedAvoid
import Q473Plus.Effect.FixedPower
import Q473Plus.Effect.RealizedTarget
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

open Q473Plus.Effect.FiniteProof.Strat22

set_option maxHeartbeats 3200000 in
theorem positive_seed_attained {G : GeometricFamily K} (good : Good G)
    (ih : ∀ H : GeometricFamily K, Good H →
      Prod.Lex (· < ·) (· < ·) (size H) (size G) →
      ∃ M : ℕ, ∀ m, H.occurs m → m ≤ M) :
    ∃ a : Ranked K, a.family = G ∧ AtlasLocal a ∧ a.rank = size G ∧
    ∀ (n : ℕ) (C : SeedAtlas a n)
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
    (ext : NormalizedExtension),
    ExactAnswer t solvers (fun Z =>
      let U := pullback.fst (a.family.powers.q n ≫ a.family.t) f '' (j '' (p ⁻¹' Zᶜ))
      IsOpen U ∧ U.Nonempty ∧
    ∃ i, seedValid C.x C.E C.rel i = true ∧
      let s := seedStage a n C.D C.chart C.x i
      ∃ h : s.Valid, s.V n ⊆ U ∧
        (∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
          z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ s.V n) ∧
        (∀ z : Option (Fin n), Prod.Lex (· < ·) (· < ·)
          (s.actualLabels h (some z)).rank a.rank ∧ AtlasLocal (s.actualLabels h (some z))) ∧
        ∃ (B : ℕ) (cost : Fin n → ℕ),
          (∀ k, (s.actualLabels h (some none)).family.occurs k → k ≤ B) ∧
          (∀ e k, (s.actualLabels h (some (some e))).family.occurs k → k ≤ cost e) ∧
          (∀ m, a.family.occurs m → m ≤ max B (Finset.univ.sup cost)) ∧
          (∀ m, G.occurs m → m ≤ max B (Finset.univ.sup cost)) ∧
          (n = 0 → ∀ m, G.occurs m → m ≤ B)) := by
  obtain ⟨a,e,ha,rank⟩ := attained good
  refine ⟨a,e,ha,rank,?_⟩
  intro n C L I _ _ _ _ f Y T _ j _ p _ t compat g _ _ _ empty solvers citations dim hd dimension general ext
  have recBound : ∀ c : Ranked K, Prod.Lex (· < ·) (· < ·) c.rank a.rank →
      AtlasLocal c → ∃ M : ℕ, ∀ m, c.family.occurs m → m ≤ M := by
    intro c lt hc
    obtain ⟨goodC,dropC⟩ := smaller (H := c.family) rank ⟨c,lt⟩ rfl hc
    exact ih c.family goodC dropC
  obtain ⟨R,ring,dom,alg,u,imm,r,base,op,ne,i,test,h,sub,avoid,drops,B,cost,bc,fc,parent⟩ :=
    positive_seed_rank_exact C f j p t compat g empty solvers citations hd dimension general ext ha recBound
  have rootBound : ∀ m, G.occurs m → m ≤ max B (Finset.univ.sup cost) := by
    rw [← e]
    exact parent
  refine ⟨R,ring,dom,alg,u,imm,r,base,op,ne,i,test,h,sub,avoid,drops,B,cost,bc,fc,parent,rootBound,?_⟩
  intro hn m hm
  have small : Finset.univ.sup cost ≤ B := by
    apply Finset.sup_le
    intro j _
    exact (Nat.not_lt_zero _ (lt_of_lt_of_eq j.isLt hn)).elim
  exact (rootBound m hm).trans (max_le le_rfl small)

#print axioms positive_seed_attained
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
