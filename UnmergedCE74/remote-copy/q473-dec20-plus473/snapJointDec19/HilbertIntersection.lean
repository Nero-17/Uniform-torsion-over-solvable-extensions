import HilbertSeed
import HilbertAffine
import HilbertDense
import HilbertFinite
import HilbertDomain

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

theorem hilbertIntersection [(a.family.powers.W n).IsSeparated]
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (source : B.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K B.R))) :
    ∃ link : Query K (Fin C.m ⊕ Fin B.m),
      ∀ (T : Type) [Field T] [Algebra K T] (k : ℕ),
      (∀ (x : Fin B.m → T) y z, holds id link (Sum.elim y x) →
        holds id link (Sum.elim z x) → y = z) ∧
      (∀ x : Fin B.m → T, holds id (patchBase B.E) x ↔ ∃ t, chartPoint B x t) ∧
      (∀ (x : Fin B.m → T) t, holds id (patchBase B.E) x → chartPoint B x t →
        (holds id (seed23Domain C k link) x ↔ t ∈ (seedStage a n C.D C.chart C.x k).V n)) := by
  letI : IsDominant C.chart := by rw [isDominant_iff]; exact C.dense
  letI : IsDominant B.chart := by rw [isDominant_iff]; exact B.dense
  obtain ⟨i,_,_⟩ := hilbertAffineChart C.chart B.chart
  have dense : DenseRange (i.hom ≫ pullback.fst C.chart B.chart ≫ C.chart) := by
    rw [← isDominant_iff]
    exact hilbertDenseChart C.chart B.chart i
  letI : IsDomain Γ(pullback C.chart B.chart, ⊤) :=
    hilbertDomain C B i dense
  have ft : LocallyOfFiniteType (C.chart ≫ (a.family.powers.q n ≫ a.family.t)) := by
    rw [base]
    exact generated_ft C.x C.full
  obtain ⟨D,j,comm,dbase⟩ := hilbertSeed C B i dense ft
  exact monoModelIntersection C B D j comm base source dbase

#print axioms hilbertIntersection
end Q473Plus.Effect.FiniteProof.Project19

