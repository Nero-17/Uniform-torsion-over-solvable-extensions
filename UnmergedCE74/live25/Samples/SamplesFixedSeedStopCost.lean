import SamplesPrefixStop
import SamplesSeedRankExact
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

set_option maxHeartbeats 1800000 in
theorem positive_seed_fixed_stop_suffix_cost (C : SeedAtlas a n)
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
    (ext : NormalizedExtension) (ha : AtlasLocal a)
    (ih : ∀ c : Ranked K, Prod.Lex (· < ·) (· < ·) c.rank a.rank →
      AtlasLocal c → ∃ M : ℕ, ∀ m, c.family.occurs m → m ≤ M) :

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
          ∀ (b : Spec (CommRingCat.of K) ⟶ a.family.B) (k : ℕ)
            (points : Fin k ↪ a.family.points b), a.family.valid b →
            ∀ xs : List ℕ, xs.length ≤ n → a.family.powers.good s.V points xs.reverse →
              ∃ (ys : List ℕ) (hi : ys.length < n), xs <+: ys ∧
                a.family.powers.good s.V points ys.reverse ∧
                (∀ x < k, ¬ a.family.powers.good s.V points (ys ++ [x]).reverse) ∧
                (s.actualLabels h (some (some ⟨ys.length, hi⟩))).family.occurs k ∧
                k ≤ cost ⟨ys.length, hi⟩ ∧
                cost ⟨ys.length, hi⟩ ≤
                  (Finset.univ.filter (fun e : Fin n => xs.length ≤ e.val)).sup cost ∧
                (Finset.univ.filter (fun e : Fin n => xs.length ≤ e.val)).sup cost ≤
                  max B (Finset.univ.sup cost)) := by
  obtain ⟨R,ring,dom,alg,c,imm,r,base,op,ne,i,test,h,sub,avoid,rank,B,cost,bc,fc,parent⟩ :=
    positive_seed_rank_exact C f j p t compat g empty solvers citations hd dimension general ext ha ih
  refine ⟨R,ring,dom,alg,c,imm,r,base,op,ne,i,test,h,sub,avoid,rank,B,cost,bc,fc,parent,?_⟩
  intro b k points hb xs le good
  obtain ⟨ys,hi,hp,hg,stop,actual⟩ :=
    (seedStage a n C.D C.chart C.x i).prefixStop h points hb avoid xs le good
  refine ⟨ys,hi,hp,hg,stop,actual,fc ⟨ys.length,hi⟩ k actual,?_,?_⟩
  · apply Finset.le_sup (f := cost)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change xs.length ≤ ys.length
    obtain ⟨tail, he⟩ := hp
    rw [← he, List.length_append]
    omega
  · apply Finset.sup_le
    intro e _
    exact (Finset.le_sup (f := cost) (Finset.mem_univ e)).trans (le_max_right _ _)

#print axioms positive_seed_fixed_stop_suffix_cost
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

