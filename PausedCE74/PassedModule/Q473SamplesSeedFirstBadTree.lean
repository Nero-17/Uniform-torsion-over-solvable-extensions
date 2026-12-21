import Q473SamplesFirstBadOrdered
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

set_option maxHeartbeats 1800000 in
theorem positive_seed_first_bad_tree (C : SeedAtlas a n)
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
          ∀ u : Fin n → Fin m,
          let xs := List.ofFn (fun j => (u j).val)
          ∃ l ≤ n, (¬ a.family.powers.good s.V points (xs.take l).reverse) ∧
            (∀ j < l, a.family.powers.good s.V points (xs.take j).reverse) ∧
            ∀ {α : Type} [DecidableEq α] [Encodable α]
              (verify : α → Instruction α → ℕ → Bool) (occ : α → ℕ → Prop),
              (∀ x v t, verify x v t = true → ∀ k, occ x k → sampleCheck occ k v) →
              ∀ tag : Option (Fin n) → α,
              (∀ e k, (s.actualLabels h (some e)).family.occurs k → occ (tag e) k) →
              ∀ trees : ∀ e, ∃ d, Derives (readPlans (parseCode verify)) (tag e, d),
              m ≤ Finset.univ.sup (fun e : Fin n =>
                (FiniteProof.bound (readPlans (parseCode verify)) (tag (some e)) (trees (some e))).val) ∨
              (l = 0 ∧ (s.actualLabels h (some none)).family.occurs m ∧
                m ≤ (FiniteProof.bound (readPlans (parseCode verify)) (tag none) (trees none)).val)) := by
  obtain ⟨R,ring,dom,alg,c,imm,r,base,op,ne,i,test,h,sub,avoid,_⟩ :=
    positive_seed_same_base C f j p t compat g empty solvers citations hd dimension general ext
  refine ⟨R,ring,dom,alg,c,imm,r,base,op,ne,i,test,h,sub,avoid,?_⟩
  intro b m points hb u
  let s := seedStage a n C.D C.chart C.x i
  obtain ⟨l,le,bad,earlier,_⟩ := s.firstBadOrderedCoordinate points hb avoid u
  refine ⟨l,le,bad,earlier,?_⟩
  intro α dec enc verify occ safe tag root trees
  apply or_iff_not_imp_left.mpr
  intro hlarge
  obtain ⟨prefixes,_,exc,bound⟩ :=
    s.samples_parsed_points_ordered h avoid verify occ safe tag root trees points hb
      (lt_of_not_ge hlarge)
  refine ⟨?_,exc,bound⟩
  by_contra! hp
  exact prefixes [] (Nat.zero_le n) (by simpa using earlier 0 (by omega))

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
