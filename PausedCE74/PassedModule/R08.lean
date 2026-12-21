import P08
import G64Avoid
import Q473SamplesAvoidSeed
import Q473SamplesStageOrdered
import Positive
import Q473Plus.Effect.SeedAvoid
import Q473Plus.Effect.FixedPower
import Q473Plus.Effect.RealizedTarget
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

open scoped Classical
set_option maxHeartbeats 1800000 in
theorem positive_seed_first_geometric_pool (C : SeedAtlas a n)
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
    (∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ U) ∧
    ∃ original i : ℕ, seedValid C.x C.E C.rel original = true ∧
      (seedStage a n C.D C.chart C.x original).Valid ∧
      (seedStage a n C.D C.chart C.x original).V n ⊆ U ∧
      i ≤ original ∧
      (∀ k < i, seedValid C.x C.E C.rel k = true →
        (seedStage a n C.D C.chart C.x k).Valid →
        ¬ (seedStage a n C.D C.chart C.x k).V n ⊆ U) ∧
      seedValid C.x C.E C.rel i = true ∧
      (∀ N : ℕ, i < N → i ∈ (Finset.range N).filter
        (fun k => seedValid C.x C.E C.rel k = true)) ∧
      let s := seedStage a n C.D C.chart C.x i
      ∃ h : s.Valid, s.V n ⊆ U ∧
      ∀ M B : ℕ,
        (∀ i : Fin n, ∀ k, (s.actualLabels h (some (some i))).family.occurs k → k ≤ M) →
        (∀ k, (s.actualLabels h (some none)).family.occurs k → k ≤ B) →
        ∀ m, a.family.occurs m → m ≤ max M B ∧ (M < m →
    ∃ (pool : Finset ℕ) (op : List ℕ → Prop), m = pool.card ∧
      (∀ xs : List ℕ, ∀ hi : xs.length < n, (∀ x ∈ xs, x ∈ pool) → op xs →
        (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs
          (pool.filter (fun x => ¬ op (xs ++ [x]))).card) ∧
      (∀ i ≤ n, ∀ u : Fin i → ↥pool, ¬ op (List.ofFn (fun j => (u j).val))) ∧
      (s.actualLabels h (some none)).family.occurs m)) := by
  classical
  obtain ⟨R,ring,dom,alg,k,imm,r,base,op,ne,avoidU,original,ok,_,valid,subOrig,_⟩ :=
    positive_seed_ordered_eventual_pool C f j p t compat g empty solvers citations hd dimension general ext
  have chooseFirst (U : Set (a.family.powers.W n))
      (sub0 : (seedStage a n C.D C.chart C.x original).V n ⊆ U) :
      ∃ i : ℕ, i ≤ original ∧
        (∀ l < i, seedValid C.x C.E C.rel l = true →
          (seedStage a n C.D C.chart C.x l).Valid →
          ¬ (seedStage a n C.D C.chart C.x l).V n ⊆ U) ∧
        seedValid C.x C.E C.rel i = true ∧
        (seedStage a n C.D C.chart C.x i).Valid ∧
        (seedStage a n C.D C.chart C.x i).V n ⊆ U := by
    have ex : ∃ l : ℕ, seedValid C.x C.E C.rel l = true ∧
        (seedStage a n C.D C.chart C.x l).Valid ∧
        (seedStage a n C.D C.chart C.x l).V n ⊆ U := ⟨original,ok,valid,sub0⟩
    refine ⟨Nat.find ex, Nat.find_min' ex ⟨ok,valid,sub0⟩, ?_, Nat.find_spec ex⟩
    intro l hl good vh contained
    exact Nat.find_min ex hl ⟨good,vh,contained⟩
  obtain ⟨i,le,first,test,h,sub⟩ := chooseFirst _ subOrig
  refine ⟨R,ring,dom,alg,k,imm,r,base,op,ne,avoidU,original,i,ok,valid,subOrig,
    le,first,test,?_,h,sub,?_⟩
  · intro N hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, test⟩
  intro M B bounds bottom m hm
  have avoid := Stage.g64AvoidOfSubset (seedStage a n C.D C.chart C.x i) sub avoidU
  have ordered := fun large : M < m =>
    Stage.samplesOrderedActual (seedStage a n C.D C.chart C.x i) h avoid M m bounds large hm
  refine ⟨?_,ordered⟩
  rcases le_or_gt m M with small | large
  · exact small.trans (le_max_left _ _)
  obtain ⟨_,_,_,_,_,exc⟩ := ordered large
  exact (bottom m exc).trans (le_max_right _ _)

#print axioms positive_seed_first_geometric_pool
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

