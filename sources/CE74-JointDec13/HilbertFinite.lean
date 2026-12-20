import Q473Plus.Effect.ProjectedDominance
import Q473Plus.Effect.SeedAtlas

namespace Q473Plus.Effect.FiniteProof.Project19
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] [DecidableEq K] [Encodable K]
    {a : Ranked K} {n : ℕ} (C B : SeedAtlas a n)

theorem hilbertSeedFinite : Algebra.FiniteType K C.R :=
  generated_finiteType C.x C.full

theorem hilbertFinite {R : Type} [CommRing R] [Algebra K R]
    (i : Spec (CommRingCat.of R) ≅ pullback C.chart B.chart)
    (comm : (i.hom ≫ pullback.fst C.chart B.chart) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)) =
      Spec.map (CommRingCat.ofHom (algebraMap K R))) :
    Algebra.FiniteType K R := by
  have ft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K C.R))) :=
    generated_ft C.x C.full
  have h : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K R))) := by
    rw [← comm]
    infer_instance
  exact RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h)

end Q473Plus.Effect.FiniteProof.Project19
