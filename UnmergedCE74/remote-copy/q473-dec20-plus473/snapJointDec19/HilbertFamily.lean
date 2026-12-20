import HilbertIntersection
import HilbertSeparated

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

theorem hilbertFamily {ι : Type} (A : ι → SeedAtlas a n)
    [IsSeparated a.family.π] [a.family.B.IsSeparated]
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (source : ∀ b, (A b).chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K (A b).R))) :
    ∃ link : ∀ b, Query K (Fin C.m ⊕ Fin (A b).m),
      ∀ b (T : Type) [Field T] [Algebra K T] (k : ℕ),
      (∀ (x : Fin (A b).m → T) y z, holds id (link b) (Sum.elim y x) →
        holds id (link b) (Sum.elim z x) → y = z) ∧
      (∀ x : Fin (A b).m → T, holds id (patchBase (A b).E) x ↔ ∃ t, chartPoint (A b) x t) ∧
      (∀ (x : Fin (A b).m → T) t, holds id (patchBase (A b).E) x → chartPoint (A b) x t →
        (holds id (seed23Domain C k (link b)) x ↔
          t ∈ (seedStage a n C.D C.chart C.x k).V n)) := by
  letI := hilbertSeparated a.family n
  exact Classical.axiomOfChoice (fun b => hilbertIntersection C (A b) base (source b))

#print axioms hilbertFamily
end Q473Plus.Effect.FiniteProof.Project19
