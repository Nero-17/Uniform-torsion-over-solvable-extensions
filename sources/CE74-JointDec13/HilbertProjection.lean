import MonoModelPullback

namespace Q473Plus.Effect.FiniteProof.Project19
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open Payload.GeometricFamily Payload.GeometricFamily.Ranked
  Payload.GeometricFamily.Ranked.ChildTags Atlas
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1600000

theorem hilbertProjection {ι : Type*} {X Y S : Scheme} {U : ι → Scheme}
    (f : ∀ i, U i ⟶ S) (g : Y ⟶ S)
    (cover : ∀ p : X ⟶ S, ∃ i, ∃ q : X ⟶ U i, q ≫ f i = p)
    (x : X ⟶ Y) :
    ∃ i, ∃ z : X ⟶ pullback (f i) g, z ≫ pullback.snd (f i) g = x := by
  obtain ⟨i,q,h⟩ := cover (x ≫ g)
  exact ⟨i, pullback.lift q x h, pullback.lift_snd _ _ _⟩

theorem hilbertSeedProjection {K Ω : Type} [Field K] [DecidableEq K] [Encodable K]
    [Field Ω] [Algebra K Ω] {a : Ranked K} {n : ℕ} {ι : Type*}
    (C : ι → SeedAtlas a n) (B : SeedAtlas a n)
    (cover : ∀ w : B.R →ₐ[K] Ω, ∃ i, ∃ v : (C i).R →ₐ[K] Ω,
      Payload.chartPoint (C i).chart v = Payload.chartPoint B.chart w)
    (w : B.R →ₐ[K] Ω) :
    ∃ i, ∃ z : Spec (CommRingCat.of Ω) ⟶ pullback (C i).chart B.chart,
      z ≫ pullback.snd (C i).chart B.chart = Spec.map (CommRingCat.ofHom w.toRingHom) := by
  obtain ⟨i,v,h⟩ := cover w
  refine ⟨i, pullback.lift (Spec.map (CommRingCat.ofHom v.toRingHom))
    (Spec.map (CommRingCat.ofHom w.toRingHom)) h, ?_⟩
  exact pullback.lift_snd _ _ _

end Q473Plus.Effect.FiniteProof.Project19
