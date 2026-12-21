import InnerPathChosenAtlas62
namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Extend19 Atlas
open Payload.GeometricFamily Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 5200

inductive CheckedProjection66 {K : Type} [Field K] [NumberField K] [DecidableEq K]
    [Encodable K] (n : ℕ) (base : ℕ → Prop) (children : ℕ → ℕ → Prop) :
    GeometricFamily K → Prop where
  | mk {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (a : Ranked K) (C : SeedAtlas a n)
    (machine : Nat.Partrec.Code) (solver : Input × ℤ →. Cut)
    (impl : Implements machine solver) (generate : ℕ → Option RawRequest)
    (safe : ∀ v req, generate v = some req → planValid C Ω solver req)
    (k : ℕ) (q : Query K (Fin C.m))
    (ok : runCandidate machine (planInput generate) (compilePlan C generate) k = some q)
    (i : ℕ)
    (top : ∀ (y : Fin C.m → Ω) z, chartPoint C y z →
      z ∈ (seedStage a n C.D C.chart C.x i).V n → Atlas.Query.holds id q y)
    (charts :
      let s := seedStage a n C.D C.chart C.x i
      InnerPathAtlasCover62 (a.family.powers.basePart s.V) base ∧
      ∀ j, j < n → InnerPathAtlasCover62 (a.family.powers.fibrePart s.V j) (children j)) :
    CheckedProjection66 n base children a.family

theorem checkedProjection66 {K : Type} [Field K] [NumberField K] [DecidableEq K]
    [Encodable K] {n : ℕ} {base : ℕ → Prop} {children : ℕ → ℕ → Prop}
    {H : GeometricFamily K} (cert : CheckedProjection66 n base children H) :
    ∃ V : ∀ j, Set ↥(H.powers.W j),
      (∀ m, 0 < m → (H.powers.basePart V).occurs m → base m) ∧
      (∀ j, j < n → ∀ m, 0 < m → (H.powers.fibrePart V j).occurs m → children j m) ∧
      (∀ z : Spec (CommRingCat.of K) ⟶ H.powers.W n,
        z ≫ H.powers.q n ≫ H.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ V n) := by
  cases cert with
  | mk a C machine solver impl generate safe k q ok i top charts =>
    exact innerPathChosenAtlas62 C machine solver impl generate safe k q ok base children i top charts

#print axioms checkedProjection66
end Q473Plus.Effect.FiniteProof
