import SamplesSeedDiagonal119
import FiberStageFullPool
import SamplesSeedCountedPoints112
import SamplesSeedCountedCore116
import SamplesSeedAllPoints110
import CommonCertifiedFamily
import CommonDominantFamily
import CommonProjectiveHit
import SamplesSeedOrderedGeometry108
import SamplesAllTuples109
import CommonHitCount
import SamplesSeedOrderedThreshold105
import AtlasSourceEmptyCount
import SamplesSeedRankExact
import SamplesFibreThreshold67
import SamplesSeedRankParent
import Q473SamplesSeedSameBase
import Q473SamplesSeedPrefixes
import SamplesEmptyPrefixActualBase
import PositiveSeed
import Q473Plus.Effect.SeedAvoid
import Q473Plus.Effect.FixedPower
import Q473Plus.Effect.RealizedTarget
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

set_option maxHeartbeats 1800000 in
theorem positive_seed_each_branch126 (C : SeedAtlas a n)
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
    [NumberField K] [Algebra K ℂ] (ref : SimmonsTowsner (AlgebraicClosure K))
    (charts : ∀ (d : Ranked K) (m : ℕ),
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      0 < m → ∀ b, d.family.valid b → CertifiedPowerInput d ∨ DominantModelData d ∨ ProjectivePowerData d) :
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
          ∀ b, a.family.valid b →
          ∃ m : ℕ, ∃ e : Fin m ≃ a.family.points b,
            (∀ l, Nat.card (Fin l → a.family.points b) = m ^ l ∧
              Nat.card (Fin l → a.family.points b) ≤ (max B (Finset.univ.sup cost)) ^ l) ∧
            (∀ l : ℕ, 0 < l →
              Nat.card {v : Fin l → a.family.points b // ∀ i j, v i = v j} = m) ∧
            (∀ pref : List ℕ, ∀ hi : pref.length < n,
              a.family.powers.good s.V e.toEmbedding pref.reverse →
              (s.actualLabels h (some (some ⟨pref.length,hi⟩))).family.occurs m ∨
              ∃ x : a.family.points b, a.family.powers.good s.V e.toEmbedding
                (pref ++ [(e.symm x).val]).reverse) ∧
            (∀ pref : List ℕ, ∀ hi : pref.length < n,
              cost ⟨pref.length,hi⟩ < m →
              a.family.powers.good s.V e.toEmbedding pref.reverse →
              ∃ x : a.family.points b, a.family.powers.good s.V e.toEmbedding
                (pref ++ [(e.symm x).val]).reverse) ∧
            (Finset.univ.sup cost < m →
              (a.family.powers.basePart s.V).valid b ∧ m ≤ B ∧
              ∀ j ≤ n, ∀ u : Fin j → a.family.points b,
                ¬ a.family.powers.good s.V e.toEmbedding
                  (List.ofFn (fun i => (e.symm (u i)).val)).reverse)) := by
  classical
  obtain ⟨R,ring,dom,alg,c,imm,r,base,op,ne,i,test,h,sub,avoid,ranks,B,cost,bottom,fibres,total,all⟩ :=
    positive_seed_diagonal119 C f j p t compat g empty solvers citations hd dimension general
      ext ha ref charts
  refine ⟨R,ring,dom,alg,c,imm,r,base,op,ne,i,test,h,sub,avoid,ranks,B,cost,bottom,fibres,total,?_⟩
  intro b hb
  obtain ⟨m,e,count,diag,down⟩ := all b hb
  let s := seedStage a n C.D C.chart C.x i
  have branch : ∀ pref : List ℕ, ∀ hi : pref.length < n,
      a.family.powers.good s.V e.toEmbedding pref.reverse →
      (s.actualLabels h (some (some ⟨pref.length,hi⟩))).family.occurs m ∨
      ∃ x : a.family.points b, a.family.powers.good s.V e.toEmbedding
        (pref ++ [(e.symm x).val]).reverse := by
    intro pref hi good
    apply or_iff_not_imp_left.mpr
    intro no
    by_contra fail
    obtain ⟨full,_,actual,_⟩ := s.fullBadPoolActual h e.toEmbedding hb pref hi good
    apply no
    apply actual
    apply full.mpr
    intro x hit
    apply fail
    exact ⟨e x, by simpa only [e.symm_apply_apply, List.reverse_append,
      List.reverse_singleton, List.singleton_append] using hit⟩
  refine ⟨m,e,count,diag,branch,?_,?_⟩
  · intro pref hi gt good
    exact (branch pref hi good).resolve_left
      (fun occ => (not_le_of_gt gt) (fibres ⟨pref.length,hi⟩ m occ))
  intro gt
  obtain ⟨valid,small,bad⟩ := down gt
  exact ⟨valid,small,fun j hj u => (bad j hj j u id).2⟩

#print axioms positive_seed_each_branch126
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
