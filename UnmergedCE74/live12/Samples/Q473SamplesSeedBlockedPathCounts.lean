import Q473SamplesFirstBlockedGoodPath
import Q473SamplesParsedPointsOrdered
import Q473SamplesSeedSameBase
import Q473SamplesSeedPrefixes
import SamplesEmptyPrefixActualBase
import PositiveSeed
import Q473Plus.Effect.SeedAvoid
import Q473Plus.Effect.FixedPower
import Q473Plus.Effect.RealizedTarget
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query FiniteProof
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

open scoped Classical
set_option maxHeartbeats 1800000 in
theorem positive_seed_blocked_path_counts (C : SeedAtlas a n)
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
        ∀ {b : Spec (CommRingCat.of K) ⟶ a.family.B} {m : ℕ}
          (points : Fin m ↪ a.family.points b), a.family.valid b →
          ∀ xs : List ℕ, xs.length ≤ n →
          (∀ j ≤ xs.length, a.family.powers.good s.V points (xs.take j).reverse) →
          ∃ (ys : List ℕ) (hi : ys.length < n), xs <+: ys ∧
            (∀ j ≤ ys.length, a.family.powers.good s.V points (ys.take j).reverse) ∧
            (∀ x < m, ¬ a.family.powers.good s.V points (ys ++ [x]).reverse) ∧
            ∀ {α : Type} [DecidableEq α] [Encodable α]
              (verify : α → Instruction α → ℕ → Bool) (occ : α → ℕ → Prop),
              (∀ x v t, verify x v t = true → ∀ k, occ x k → sampleCheck occ k v) →
              ∀ tag : Option (Fin n) → α,
              (∀ e k, (s.actualLabels h (some e)).family.occurs k → occ (tag e) k) →
              ∀ trees : ∀ e, ∃ d, Derives (readPlans (parseCode verify)) (tag e, d),
              (m ≤ (FiniteProof.bound (readPlans (parseCode verify))
                (tag (some ⟨ys.length, hi⟩)) (trees (some ⟨ys.length, hi⟩))).val) ∧
              ∀ j ≤ ys.length, ∀ hj : (ys.take j).length < n,
                ((Finset.range m).filter (fun x =>
                  ¬ a.family.powers.good s.V points (ys.take j ++ [x]).reverse)).card ≤
                    (FiniteProof.bound (readPlans (parseCode verify))
                      (tag (some ⟨(ys.take j).length, hj⟩))
                      (trees (some ⟨(ys.take j).length, hj⟩))).val) := by
  obtain ⟨R,ring,dom,alg,c,imm,r,base,op,ne,i,test,h,sub,avoid,_⟩ :=
    positive_seed_same_base C f j p t compat g empty solvers citations hd dimension general ext
  refine ⟨R,ring,dom,alg,c,imm,r,base,op,ne,i,test,h,sub,avoid,?_⟩
  intro b m points hb xs hlen path
  let s := seedStage a n C.D C.chart C.x i
  have good : a.family.powers.good s.V points xs.reverse := by
    simpa only [List.take_length] using path xs.length le_rfl
  obtain ⟨ys, hi, pre, _, allGood, stop, actual⟩ :=
    s.firstBlockedGoodPath h points hb avoid xs hlen good path
  refine ⟨ys, hi, pre, allGood, stop, ?_⟩
  intro α dec enc verify occ safe tag root trees
  constructor
  · exact checkedPlans (parseCode verify) occ (parse_local verify occ safe)
      (tag (some ⟨ys.length, hi⟩)) (trees (some ⟨ys.length, hi⟩)) m
      (root _ m actual)
  · intro j le hj
    have hit := s.appendBadActual h points hb (ys.take j) hj (allGood j le)
    exact checkedPlans (parseCode verify) occ (parse_local verify occ safe)
      (tag (some ⟨(ys.take j).length, hj⟩)) (trees (some ⟨(ys.take j).length, hj⟩)) _
      (root _ _ hit)

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
