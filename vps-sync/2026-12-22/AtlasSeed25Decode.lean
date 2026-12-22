import AtlasSeed24Decode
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

theorem seed25Decode
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (overBase : ∀ w : B.R →ₐ[K] Ω, Payload.chartPoint B.chart w ≫
      (a.family.powers.q n ≫ a.family.t) = Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
    (eqs : ∀ (w : B.R →ₐ[K] Ω) (v : C.R →ₐ[K] Ω),
      holds id link (Sum.elim (fun j => v (C.x j)) (fun j => w (B.x j))) ↔
        Payload.chartPoint C.chart v = Payload.chartPoint B.chart w) :
    (∀ x : Fin B.m → Ω, holds id (patchBase B.E) x ↔ ∃ t, chartPoint B x t) ∧
    (∀ (x : Fin B.m → Ω) t, holds id (patchBase B.E) x → chartPoint B x t →
      (holds id (seed23Domain C k link) x ↔ t ∈ (seedStage a n C.D C.chart C.x k).V n)) := by
  constructor
  · intro x
    rw [patchBase_spec,patch_points B.x B.full B.E B.rel x]
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨_,w,hw,rfl⟩
    · rintro ⟨_,w,hw,_⟩
      exact ⟨w,hw⟩
  · apply seed24Decode C k link (patchBase B.E) (fun x t => chartPoint B x t) base
    intro x t _ ht
    obtain ⟨w,hw,rfl⟩ := ht
    refine ⟨Payload.chartPoint B.chart w,rfl,overBase w,?_⟩
    intro v
    have e : (fun j => w (B.x j)) = x := funext hw
    exact e ▸ eqs w v

#print axioms seed25Decode
end Q473Plus.Effect.FiniteProof.Project19
