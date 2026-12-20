import MonoModelPolyMap
import MonoModelPullback
import MonoModelOverlap
import MonoModelDecode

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

theorem monoModelIntersection
    (i : Spec (CommRingCat.of D.R) ≅ pullback C.chart B.chart)
    (comm : D.chart = i.hom ≫ pullback.fst C.chart B.chart ≫ C.chart)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (source : B.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K B.R)))
    (dbase : D.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K D.R))) :
    ∃ link : Query K (Fin C.m ⊕ Fin B.m),
      ∀ (T : Type) [Field T] [Algebra K T] (k : ℕ),
      (∀ (x : Fin B.m → T) y z, holds id link (Sum.elim y x) →
        holds id link (Sum.elim z x) → y = z) ∧
      (∀ x : Fin B.m → T, holds id (patchBase B.E) x ↔ ∃ t, chartPoint B x t) ∧
      (∀ (x : Fin B.m → T) t, holds id (patchBase B.E) x → chartPoint B x t →
        (holds id (seed23Domain C k link) x ↔ t ∈ (seedStage a n C.D C.chart C.x k).V n)) := by
  have lc : (i.hom ≫ pullback.fst C.chart B.chart) ≫ C.chart = D.chart := by
    rw [Category.assoc, ← comm]
  have rc : (i.hom ≫ pullback.snd C.chart B.chart) ≫ B.chart = D.chart := by
    rw [Category.assoc, ← pullback.condition, ← comm]
  obtain ⟨f,hf⟩ := monoModelSpec (K := K) (R := C.R) (T := D.R)
    (i.hom ≫ pullback.fst C.chart B.chart) (by rw [← base, ← Category.assoc, lc, dbase])
  obtain ⟨g,hg⟩ := monoModelSpec (K := K) (R := B.R) (T := D.R)
    (i.hom ≫ pullback.snd C.chart B.chart) (by rw [← source, ← Category.assoc, rc, dbase])
  obtain ⟨l,hl⟩ := monoModelPolyMap C D f (by rw [hf,lc])
  obtain ⟨r,hr⟩ := monoModelPolyMap B D g (by rw [hg,rc])
  refine ⟨monoModelChartLink C B (monoModelOverlap C B D l r), ?_⟩
  intro T _ _ k
  exact monoModelDecode C B k _ base source (monoModelOverlap_eqs C B D l r
    (hl T) (hr T) (monoModelPullback C B D i comm base dbase))

#print axioms monoModelIntersection
end Q473Plus.Effect.FiniteProof.Project19
