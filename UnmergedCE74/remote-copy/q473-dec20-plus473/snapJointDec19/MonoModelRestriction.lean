import MonoModelChartMap
import MonoModelDecode

namespace Q473Plus.Effect.FiniteProof.Project19
open Payload hiding holds
open CategoryTheory AlgebraicGeometry Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1600000
variable {K Ω : Type} [Field K] [DecidableEq K] [Encodable K]
    [Field Ω] [Algebra K Ω] {a : Ranked K} {n : ℕ} (C B : SeedAtlas a n)

theorem monoModelRestriction (k : ℕ) (s : Fin C.m → Fin B.m)
    (f : C.R →ₐ[K] B.R) (gens : ∀ j, f (C.x j) = B.x (s j))
    (overChart : B.chart = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ C.chart)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R))) :
    let link := monoModelChartLink C B (monoModelProjection C B s)
    (∀ (x : Fin B.m → Ω) y z, holds id link (Sum.elim y x) →
      holds id link (Sum.elim z x) → y = z) ∧
    (∀ x : Fin B.m → Ω, holds id (patchBase B.E) x ↔ ∃ t, chartPoint B x t) ∧
    (∀ (x : Fin B.m → Ω) t, holds id (patchBase B.E) x → chartPoint B x t →
      (holds id (seed23Domain C k link) x ↔ t ∈ (seedStage a n C.D C.chart C.x k).V n)) := by
  refine monoModelDecode C B k (monoModelProjection C B s) base ?_
    (monoModelProjection_eqs C B s f gens overChart)
  rw [overChart, Category.assoc, base, ← Spec.map_comp]
  congr 1
  ext x
  exact f.commutes x

#print axioms monoModelRestriction
end Q473Plus.Effect.FiniteProof.Project19
