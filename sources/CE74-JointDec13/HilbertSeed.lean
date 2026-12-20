import MonoModelIntersection
import HilbertPresentation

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

theorem hilbertSeed {R : Type} [CommRing R] [IsDomain R]
    (i : Spec (CommRingCat.of R) ≅ pullback C.chart B.chart)
    (dense : DenseRange (i.hom ≫ pullback.fst C.chart B.chart ≫ C.chart))
    (ft : LocallyOfFiniteType (C.chart ≫ (a.family.powers.q n ≫ a.family.t))) :
    ∃ D : SeedAtlas a n, ∃ j : Spec (CommRingCat.of D.R) ≅ pullback C.chart B.chart,
      D.chart = j.hom ≫ pullback.fst C.chart B.chart ≫ C.chart ∧
      D.chart ≫ (a.family.powers.q n ≫ a.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap K D.R)) := by
  let chart := i.hom ≫ pullback.fst C.chart B.chart ≫ C.chart
  let f := chart ≫ (a.family.powers.q n ≫ a.family.t)
  letI := (Spec.preimage f).hom.toAlgebra
  have base : f = Spec.map (CommRingCat.ofHom (algebraMap K R)) :=
    (Spec.map_preimage f).symm
  have hft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K R))) := by
    rw [← base]
    unfold f chart
    rw [Category.assoc, Category.assoc]
    infer_instance
  have alg : Algebra.FiniteType K R :=
    RingHom.finiteType_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hft)
  obtain ⟨m,x,E,rel,full⟩ := hilbertPresentation alg
  letI := C.smooth
  letI := C.irrBase
  letI : IsOpenImmersion chart := by unfold chart; infer_instance
  exact ⟨{ R := R, m := m, chart := chart, dense := dense, x := x, E := E, rel := rel,
           full := full, hr := C.hr, hd := C.hd, dim := C.dim, D := C.D,
           bound := C.bound, irr := C.irr, fib := C.fib }, i, rfl, base⟩

#print axioms hilbertSeed
end Q473Plus.Effect.FiniteProof.Project19
