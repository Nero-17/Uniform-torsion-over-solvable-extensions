import AtlasSeed25Link
import AtlasSeed25Decode

namespace Q473Plus.Effect.FiniteProof.Project19
open Payload hiding holds
open CategoryTheory AlgebraicGeometry Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1600000
variable {K Ω : Type} [Field K] [DecidableEq K] [Encodable K]
    [Field Ω] [Algebra K Ω] {a : Ranked K} {n : ℕ} (C B : SeedAtlas a n)
    (link : Query K (Fin C.m ⊕ Fin B.m))

def monoModelChartLink : Query K (Fin C.m ⊕ Fin B.m) :=
  .both (rename Sum.inl (patchBase C.E)) (.both (rename Sum.inr (patchBase B.E)) link)

theorem monoModelChartLink_spec (x : Fin B.m → Ω) (y : Fin C.m → Ω) :
    holds id (monoModelChartLink C B link) (Sum.elim y x) ↔
      holds id (patchBase C.E) y ∧ holds id (patchBase B.E) x ∧
        holds id link (Sum.elim y x) := by
  simp only [monoModelChartLink, holds, holds_rename]
  <;> rfl

theorem monoModelChartSingle
    (eqs : ∀ (w : B.R →ₐ[K] Ω) (v : C.R →ₐ[K] Ω),
      holds id link (Sum.elim (fun j => v (C.x j)) (fun j => w (B.x j))) →
        Payload.chartPoint C.chart v = Payload.chartPoint B.chart w) :
    ∀ (x : Fin B.m → Ω) y z, holds id (monoModelChartLink C B link) (Sum.elim y x) →
      holds id (monoModelChartLink C B link) (Sum.elim z x) → y = z := by
  apply seed25Link C (monoModelChartLink C B link) B.x B.full B.chart
  · intro x y h
    exact ((monoModelChartLink_spec C B link x y).mp h).1
  · intro x v h
    obtain ⟨_,hx,hl⟩ := (monoModelChartLink_spec C B link x _).mp h
    obtain ⟨w,hw⟩ := (Payload.patch_points B.x B.full B.E B.rel x).mp
      ((patchBase_spec _ _).mp hx)
    refine ⟨w,hw,eqs w v ?_⟩
    have e : (fun j => w (B.x j)) = x := funext hw
    rw [e]
    exact hl

theorem monoModelChartEquations
    (eqs : ∀ (w : B.R →ₐ[K] Ω) (v : C.R →ₐ[K] Ω),
      holds id link (Sum.elim (fun j => v (C.x j)) (fun j => w (B.x j))) ↔
        Payload.chartPoint C.chart v = Payload.chartPoint B.chart w)
    (w : B.R →ₐ[K] Ω) (v : C.R →ₐ[K] Ω) :
    holds id (monoModelChartLink C B link)
      (Sum.elim (fun j => v (C.x j)) (fun j => w (B.x j))) ↔
      Payload.chartPoint C.chart v = Payload.chartPoint B.chart w := by
  rw [monoModelChartLink_spec, eqs w v]
  refine ⟨fun h => h.2.2, fun h => ⟨?_,?_,h⟩⟩
  · exact (patchBase_spec _ _).mpr ((Payload.patch_points C.x C.full C.E C.rel _).mpr
      ⟨v,fun _ => rfl⟩)
  · exact (patchBase_spec _ _).mpr ((Payload.patch_points B.x B.full B.E B.rel _).mpr
      ⟨w,fun _ => rfl⟩)

#print axioms monoModelChartSingle
#print axioms monoModelChartEquations
end Q473Plus.Effect.FiniteProof.Project19
