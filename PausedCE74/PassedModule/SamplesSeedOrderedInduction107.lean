import SamplesSeedOrderedThreshold105
import SamplesRankTerminal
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
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

set_option maxHeartbeats 1800000 in
theorem positive_seed_ordered_induction107 (C : SeedAtlas a n)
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
    (step : ∀ A : Ranked K, AtlasLocal A →
      (∃ B : ℕ, ∀ b, A.family.valid b → Nonempty (A.family.points b ↪ Fin B)) ∨
      ∃ (l : ℕ) (D : SeedAtlas A l) (i : ℕ),
        let s := seedStage A l D.D D.chart D.x i
        s.Valid ∧ ∀ z : Spec (CommRingCat.of K) ⟶ A.family.powers.W l,
          z ≫ A.family.powers.q l ≫ A.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ s.V l) :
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
          ∀ {b : Spec (CommRingCat.of K) ⟶ a.family.B} {m : ℕ}
            (points : Fin m ↪ a.family.points b), a.family.valid b →
            Finset.univ.sup cost < m →
            (∀ j ≤ n, ∀ u : Fin j → Fin m,
              ¬ a.family.powers.good s.V points (List.ofFn (fun i => (u i).val)).reverse) ∧
            (a.family.powers.basePart s.V).valid b ∧
            (s.actualLabels h (some none)).family.occurs m ∧ m ≤ B) := by
  have bounded : ∀ A : Ranked K, AtlasLocal A →
      ∃ M : ℕ, ∀ m, A.family.occurs m → m ≤ M := by
    apply rankPointsTerminal
    intro A hA
    rcases step A hA with terminal | ⟨l,D,i,valid,avoid⟩
    · exact Or.inl terminal
    · exact Or.inr ⟨l,seedStage A l D.D D.chart D.x i,valid,avoid⟩
  exact positive_seed_ordered_threshold105 C f j p t compat g empty solvers citations hd
    dimension general ext ha (fun c _ hc => bounded c hc)

#print axioms positive_seed_ordered_induction107
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
