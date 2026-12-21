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
theorem positive_seed_point_bound (C : SeedAtlas a n)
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
        ∀ {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
          (points : Fin k ↪ a.family.points b), a.family.valid b →
          (∀ xs : List ℕ, xs.length = n → ¬ a.family.powers.good s.V points xs) ∧
          ∀ M B : ℕ,
          (∀ e : Fin n, ∀ l, (s.actualLabels h (some (some e))).family.occurs l → l ≤ M) →
          (∀ l, (s.actualLabels h (some none)).family.occurs l → l ≤ B) →
          k ≤ max M B ∧ (M < k →
            (∀ l ≤ n, ∀ u : Fin l → Fin k,
              ¬ a.family.powers.good s.V points (List.ofFn (fun e => (u e).val)).reverse) ∧
            ¬ a.family.powers.good s.V points [] ∧
            (a.family.powers.basePart s.V).valid b ∧ k ≤ B)) := by
  obtain ⟨R,ring,dom,alg,c,imm,r,base,op,ne,i,test,h,sub,avoid,down⟩ :=
    positive_seed_same_base C f j p t compat g empty solvers citations hd dimension general ext
  refine ⟨R,ring,dom,alg,c,imm,r,base,op,ne,i,test,h,sub,avoid,?_⟩
  intro b k points hb
  let s := seedStage a n C.D C.chart C.x i
  constructor
  · intro xs len good
    obtain ⟨hx,hit⟩ := good
    have top : ∀ l, l = n → ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W l,
        z ≫ a.family.powers.q l ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V l := by
      rintro _ rfl
      exact avoid
    exact top xs.length len (a.family.powers.tuple points xs hx).val
      (by rw [← Category.assoc, (a.family.powers.tuple points xs hx).property, hb.1]) hit
  · intro M B fibres bottom
    by_cases large : M < k
    · obtain ⟨valid,occ,allLists,allTuples⟩ := down points hb fibres large
      have small := bottom k occ
      exact ⟨small.trans (le_max_right _ _), fun _ =>
        ⟨allTuples,allLists [] (Nat.zero_le n),valid,small⟩⟩
    · exact ⟨(le_of_not_gt large).trans (le_max_left _ _), fun lt => (large lt).elim⟩

#print axioms positive_seed_point_bound
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
