import MonoModelCharts

namespace Q473Plus.Effect.FiniteProof.Project19
open Payload hiding holds
open CategoryTheory AlgebraicGeometry Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1600000
variable {K Ω : Type} [Field K] [DecidableEq K] [Encodable K]
    [Field Ω] [Algebra K Ω] {a : Ranked K} {n : ℕ} (C B : SeedAtlas a n)
    (k : ℕ) (link : Query K (Fin C.m ⊕ Fin B.m))

theorem monoModelDecode
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (source : B.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K B.R)))
    (eqs : ∀ (w : B.R →ₐ[K] Ω) (v : C.R →ₐ[K] Ω),
      holds id link (Sum.elim (fun j => v (C.x j)) (fun j => w (B.x j))) ↔
        Payload.chartPoint C.chart v = Payload.chartPoint B.chart w) :
    (∀ (x : Fin B.m → Ω) y z, holds id (monoModelChartLink C B link) (Sum.elim y x) →
      holds id (monoModelChartLink C B link) (Sum.elim z x) → y = z) ∧
    (∀ x : Fin B.m → Ω, holds id (patchBase B.E) x ↔ ∃ t, chartPoint B x t) ∧
    (∀ (x : Fin B.m → Ω) t, holds id (patchBase B.E) x → chartPoint B x t →
      (holds id (seed23Domain C k (monoModelChartLink C B link)) x ↔
        t ∈ (seedStage a n C.D C.chart C.x k).V n)) := by
  refine ⟨monoModelChartSingle C B link (fun w v => (eqs w v).mp),
    seed25Decode C B k (monoModelChartLink C B link) base ?_
      (monoModelChartEquations C B link eqs)⟩
  intro w
  change (Spec.map (CommRingCat.ofHom w.toRingHom) ≫ B.chart) ≫ _ = _
  rw [Category.assoc, source, ← Spec.map_comp]
  congr 1
  ext x
  exact w.commutes x

#print axioms monoModelDecode
end Q473Plus.Effect.FiniteProof.Project19
