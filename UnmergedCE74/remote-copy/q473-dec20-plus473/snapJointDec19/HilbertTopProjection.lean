import HilbertProjection
import Mathlib.AlgebraicGeometry.PullbackCarrier

namespace Q473Plus.Effect.FiniteProof.Project19
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Payload.GeometricFamily Payload.GeometricFamily.Ranked
  Payload.GeometricFamily.Ranked.ChildTags
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option synthInstance.maxSize 5200

theorem hilbertTopProjection {K : Type} [Field K] [DecidableEq K] [Encodable K]
    {a : Ranked K} {n : ℕ} {ι : Type*}
    (C : ι → SeedAtlas a n) (B : SeedAtlas a n)
    (cover : ∀ y : a.family.powers.W n, ∃ i, y ∈ Set.range (C i).chart)
    (x : Spec (CommRingCat.of B.R)) :
    ∃ i, x ∈ Set.range (pullback.fst B.chart (C i).chart) := by
  obtain ⟨i,h⟩ := cover (B.chart x)
  refine ⟨i, ?_⟩
  rw [Scheme.Pullback.range_fst]
  exact h

#print axioms hilbertTopProjection
end Q473Plus.Effect.FiniteProof.Project19
