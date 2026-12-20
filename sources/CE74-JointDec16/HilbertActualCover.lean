import HilbertBaseInput
import HilbertFiniteOpens

namespace Q473Plus.Effect.FiniteProof.Project19
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Payload.GeometricFamily Payload.GeometricFamily.Ranked
  Payload.GeometricFamily.Ranked.ChildTags
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1800000

theorem hilbertActualCover {K : Type} [Field K] [DecidableEq K] [Encodable K]
    {a : Ranked K} {n : ℕ} (C : SeedAtlas a n)
    [CompactSpace (a.family.powers.W n)] [IsIntegral (a.family.powers.W n)]
    [LocallyOfFiniteType (a.family.powers.q n ≫ a.family.t)] :
    ∃ (ι : Type) (_ : Finite ι) (B : ι → SeedAtlas a n),
      (∀ i, (B i).chart ≫ (a.family.powers.q n ≫ a.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap K (B i).R))) ∧
      (∀ y : a.family.powers.W n, ∃ i, y ∈ Set.range (B i).chart) ∧
      ∀ x : Spec (CommRingCat.of C.R), ∃ i,
        x ∈ Set.range (pullback.fst C.chart (B i).chart) := by
  classical
  obtain ⟨s, hs, cov⟩ := hilbertFiniteOpens (a.family.powers.W n)
  obtain ⟨B,hB⟩ := hilbertBaseFamily C (fun i : ↥s => i.val)
    (fun i => (hs i.val i.property).1) (fun i => (hs i.val i.property).2)
  have cover (y : a.family.powers.W n) : ∃ i, y ∈ Set.range (B i).chart := by
    obtain ⟨U,hU,hy⟩ := cov y
    refine ⟨⟨U,hU⟩,?_⟩
    rw [(hB ⟨U,hU⟩).1]
    exact hy
  exact ⟨↥s, inferInstance, B, fun i => (hB i).2, cover, hilbertTopProjection B C cover⟩

#print axioms hilbertActualCover
end Q473Plus.Effect.FiniteProof.Project19
