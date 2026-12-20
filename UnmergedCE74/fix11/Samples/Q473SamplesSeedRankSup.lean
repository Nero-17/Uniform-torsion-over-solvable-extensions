import Q473SamplesActualSup
import AtlasPowerChildren
import AtlasStrat22Rank
import PositiveSeed
import Q473Plus.Effect.SeedAvoid
import Q473Plus.Effect.FixedPower
import Q473Plus.Effect.RealizedTarget
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof.Strat22 CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

set_option maxHeartbeats 1800000 in
theorem positive_seed_rank_sup (C : SeedAtlas a n)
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
    (ext : NormalizedExtension)
    (ha : AtlasLocal a) (rank : a.rank = size a.family)
    (ih : ∀ H : Q473Plus.Effect.Payload.GeometricFamily K, Good H →
      Prod.Lex (· < ·) (· < ·) (size H) (size a.family) →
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
        ∃ cost : Option (Fin n) → ℕ,
          (∀ z m, (s.realizedBranch h z).val.family.occurs m → m ≤ cost z) ∧
          ∀ m, a.family.occurs m → m ≤ Finset.univ.sup cost) := by
  classical
  obtain ⟨R,ring,dom,alg,c,imm,r,base,op,ne,i,test,h,sub,avoid⟩ :=
    positive_seed C f j p t compat g empty solvers citations hd dimension general ext
  refine ⟨R,ring,dom,alg,c,imm,r,base,op,ne,i,test,h,sub,avoid,?_⟩
  let s := seedStage a n C.D C.chart C.x i
  have bounds (z : Option (Fin n)) : ∃ M : ℕ, ∀ m,
      (s.realizedBranch h z).val.family.occurs m → m ≤ M := by
    have loc : AtlasLocal (s.realizedBranch h z).val := by
      cases z with
      | none => exact Stage.atlasBase ha s h
      | some j => exact Stage.atlasPower ha s h j
    obtain ⟨hg, lt⟩ := smaller rank (s.realizedBranch h z) rfl loc
    exact ih _ hg lt
  obtain ⟨cost,hc⟩ := Classical.axiomOfChoice bounds
  exact ⟨cost, hc, s.samplesActualSup h avoid cost hc⟩

#print axioms positive_seed_rank_sup
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
