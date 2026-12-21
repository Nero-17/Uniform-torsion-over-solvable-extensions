import FiberSeedLastMin
import AtlasStrat22Rank
import FiberLastPoolRankEmitMin
import SamplesEmitPoints
import Q473SamplesSeedSameBase
import Q473SamplesSeedPrefixes
import SamplesEmptyPrefixActualBase
import PositiveSeed
import Q473Plus.Effect.SeedAvoid
import Q473Plus.Effect.FixedPower
import Q473Plus.Effect.RealizedTarget
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
open FiniteProof Machine
open scoped Classical
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

set_option maxHeartbeats 1800000 in
theorem positive_seed_last_stratified (C : SeedAtlas a n)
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
    (rank : a.rank = Strat22.size a.family)
    (ih : ∀ H : GeometricFamily K, Strat22.Good H →
      Prod.Lex (· < ·) (· < ·) (Strat22.size H) (Strat22.size a.family) →
      ∃ M : ℕ, ∀ m, H.occurs m → m ≤ M) :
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
          ∀ xs : List ℕ, ∀ hi : xs.length < n, xs.length + 1 = n → a.family.powers.good s.V points xs.reverse →
          ∀ {α : Type} [DecidableEq α] [Encodable α]
            (verify : α → Instruction α → ℕ → Bool) (occ : α → ℕ → Prop),
          (∀ x u d, verify x u d = true → ∀ m, occ x m → sampleCheck occ m u) →
          ∀ tag : α, (∀ m, (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs m →
            occ tag m) → ∀ (u : Instruction α) (d : ℕ) (yes : verify tag u d = true)
            (below : ∀ y ∈ (plans u).flatMap support,
              ∃ e, Derives (readPlans (parseCode verify)) (y,e)),
          (Finset.range k).filter (fun x =>
            ¬ a.family.powers.good s.V points (xs ++ [x]).reverse) = Finset.range k ∧
          (∀ x ∈ xs, ¬ a.family.powers.good s.V points (x :: xs.reverse)) ∧
          (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs k ∧
          (∃ M, (∀ m, (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs m → m ≤ M) ∧
            k ≤ min M (FiniteProof.bound (readPlans (parseCode verify)) tag
              (emit_code verify tag u d yes below)).val)) := by
  have ranked : ∀ c : Ranked K, Prod.Lex (· < ·) (· < ·) c.rank a.rank →
      AtlasLocal c → ∃ M : ℕ, ∀ m, c.family.occurs m → m ≤ M := by
    intro c lt loc
    obtain ⟨good, drop⟩ := Strat22.smaller rank ⟨c, lt⟩ rfl loc
    exact ih c.family good drop
  exact positive_seed_last_min C f j p t compat g empty solvers citations hd dimension general ext ha ranked

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
