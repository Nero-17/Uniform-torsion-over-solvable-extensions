import MonoModelCharts

namespace Q473Plus.Effect.FiniteProof.Project19
open Payload hiding holds
open CategoryTheory AlgebraicGeometry Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1600000
variable {K Ω : Type} [Field K] [DecidableEq K] [Encodable K]
    [Field Ω] [Algebra K Ω] {a : Ranked K} {n : ℕ} (C B D : SeedAtlas a n)
open CategoryTheory.Limits

theorem monoModelSpec {R T : Type} [CommRing R] [CommRing T] [Algebra K R] [Algebra K T]
    (g : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (sq : g ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) =
      Spec.map (CommRingCat.ofHom (algebraMap K T))) :
    ∃ f : R →ₐ[K] T, Spec.map (CommRingCat.ofHom f.toRingHom) = g := by
  have e : CommRingCat.ofHom (algebraMap K R) ≫ Spec.preimage g =
      CommRingCat.ofHom (algebraMap K T) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage]
    exact sq
  let f : R →ₐ[K] T := ⟨(Spec.preimage g).hom, fun z =>
    congrArg (fun u : CommRingCat.of K ⟶ CommRingCat.of T => u.hom z) e⟩
  exact ⟨f, Spec.map_preimage g⟩

theorem monoModelPullback
    (i : Spec (CommRingCat.of D.R) ≅ pullback C.chart B.chart)
    (comm : D.chart = i.hom ≫ pullback.fst C.chart B.chart ≫ C.chart)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (dbase : D.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K D.R)))
    (w : B.R →ₐ[K] Ω) (v : C.R →ₐ[K] Ω)
    (same : Payload.chartPoint C.chart v = Payload.chartPoint B.chart w) :
    ∃ u : D.R →ₐ[K] Ω, Payload.chartPoint C.chart v = Payload.chartPoint D.chart u := by
  let g := pullback.lift (Spec.map (CommRingCat.ofHom v.toRingHom))
    (Spec.map (CommRingCat.ofHom w.toRingHom)) same ≫ i.inv
  have h : g ≫ D.chart = Payload.chartPoint C.chart v := by
    rw [comm]
    simp [g, Payload.chartPoint]
  have sq : g ≫ Spec.map (CommRingCat.ofHom (algebraMap K D.R)) =
      Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by
    rw [← dbase, ← Category.assoc, h]
    unfold Payload.chartPoint
    rw [Category.assoc, base, ← Spec.map_comp]
    congr 1
    ext x
    exact v.commutes x
  obtain ⟨u,hu⟩ := monoModelSpec g sq
  refine ⟨u,?_⟩
  unfold Payload.chartPoint
  rw [hu]
  exact h.symm

#print axioms monoModelPullback
end Q473Plus.Effect.FiniteProof.Project19
