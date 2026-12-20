import HilbertActualCover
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

theorem hilbertActualQueries
    [CompactSpace (a.family.powers.W n)] [IsIntegral (a.family.powers.W n)]
    [LocallyOfFiniteType (a.family.powers.q n ≫ a.family.t)]
    [IsSeparated a.family.π] [a.family.B.IsSeparated]
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R))) :
    ∃ (ι : Type) (_ : Finite ι) (A : ι → SeedAtlas a n),
      (∀ y : a.family.powers.W n, ∃ i, y ∈ Set.range (A i).chart) ∧
      (∀ x : Spec (CommRingCat.of C.R), ∃ i,
        x ∈ Set.range (pullback.fst C.chart (A i).chart)) ∧
    ∃ link : ∀ b, Query K (Fin C.m ⊕ Fin (A b).m),
      ∀ b (T : Type) [Field T] [Algebra K T] (k : ℕ),
      (∀ (x : Fin (A b).m → T) y z, holds id (link b) (Sum.elim y x) →
        holds id (link b) (Sum.elim z x) → y = z) ∧
      (∀ x : Fin (A b).m → T, holds id (patchBase (A b).E) x ↔ ∃ t, chartPoint (A b) x t) ∧
      (∀ (x : Fin (A b).m → T) t, holds id (patchBase (A b).E) x → chartPoint (A b) x t →
        (holds id (seed23Domain C k (link b)) x ↔
          t ∈ (seedStage a n C.D C.chart C.x k).V n)) := by
  obtain ⟨ι,fin,A,source,cover,proj⟩ := hilbertActualCover C
  exact ⟨ι,fin,A,cover,proj,hilbertFamily C A base source⟩

#print axioms hilbertActualQueries
end Q473Plus.Effect.FiniteProof.Project19
