import InnerPathChosenSeed62
import InnerPathAtlasPull62
namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Extend19 Atlas
open Payload.GeometricFamily Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 5200

theorem innerPathChosenAtlas62 {K Ω : Type} [Field K] [NumberField K] [DecidableEq K]
    [Encodable K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {a : Ranked K} {n : ℕ} (C : SeedAtlas a n)
    (machine : Nat.Partrec.Code) (solver : Input × ℤ →. Cut)
    (impl : Implements machine solver) (generate : ℕ → Option RawRequest)
    (safe : ∀ v req, generate v = some req → planValid C Ω solver req)
    (k : ℕ) (q : Query K (Fin C.m))
    (ok : runCandidate machine (planInput generate) (compilePlan C generate) k = some q)
    (base : ℕ → Prop) (children : ℕ → ℕ → Prop)
    (i : ℕ)
    (top : ∀ (y : Fin C.m → Ω) z, chartPoint C y z →
      z ∈ (seedStage a n C.D C.chart C.x i).V n → Atlas.Query.holds id q y)
    (charts :
      let s := seedStage a n C.D C.chart C.x i
      InnerPathAtlasCover62 (a.family.powers.basePart s.V) base ∧
      ∀ j, j < n → InnerPathAtlasCover62 (a.family.powers.fibrePart s.V j) (children j)) :
    ∃ V : ∀ j, Set ↥(a.family.powers.W j),
      (∀ m, 0 < m → (a.family.powers.basePart V).occurs m → base m) ∧
      (∀ j, j < n → ∀ m, 0 < m → (a.family.powers.fibrePart V j).occurs m → children j m) ∧
      (∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
        z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ V n) := by
  obtain ⟨initial,branches⟩ := charts
  exact ⟨(seedStage a n C.D C.chart C.x i).V,initial.send,
    fun j hj => (branches j hj).send,
    innerPathChosenSeed62 C machine solver impl generate safe k q ok i top⟩

#print axioms innerPathChosenAtlas62
end Q473Plus.Effect.FiniteProof
