import AtlasSeed23Ordered
import CommonSeedAvoid
namespace Q473Plus.Effect.FiniteProof.Project19
open CategoryTheory AlgebraicGeometry Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query
open Payload hiding holds
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
variable {K Ω : Type} [Field K] [DecidableEq K] [Encodable K]
    [Field Ω] [Algebra K Ω] {a : Ranked K} {n p : ℕ} (C : SeedAtlas a n)
    (k : ℕ) (link : Query K (Fin C.m ⊕ Fin p))

def seed23Domain : Query K (Fin p) :=
  stepImage (patchBase C.E) link
    (outsideChartSet 1 (patchBase [seedFormula k]))

theorem seed23Domain_spec (x : Fin p → Ω) :
    holds id (seed23Domain C k link) x ↔
      ∃ v : C.R →ₐ[K] Ω,
        holds id link (Sum.elim (fun j => v (C.x j)) x) ∧
        (Payload.chartPoint C.chart v) (IsLocalRing.closedPoint Ω) ∈
          (seedStage a n C.D C.chart C.x k).V n := by
  rw [seed23Domain,stepImage_spec,seedStage_top]
  have live (v : C.R →ₐ[K] Ω) :
      holds id (outsideChartSet 1 (patchBase [(seedFormula k : Formula K (Fin C.m))]))
        (fun j => v (C.x j)) ↔
      (Payload.chartPoint C.chart v) (IsLocalRing.closedPoint Ω) ∈
        patchOpen C.chart (MvPolynomial.aeval C.x ((seedFormula k : Formula K (Fin C.m)).poly id)) := by
    rw [outsideChartSet_spec id (1 : K) rfl,patchBase_spec,
      show Payload.chartPoint C.chart v = Spec.map (CommRingCat.ofHom v.toRingHom) ≫ C.chart from rfl,
      patch_value_iff,expression_aeval,expression_map]
    simp
  constructor
  · rintro ⟨y,hg,he,hy⟩
    obtain ⟨v,hv⟩ := (patch_points C.x C.full C.E C.rel y).mp ((patchBase_spec _ _).mp he)
    have ey : (fun j => v (C.x j)) = y := funext hv
    refine ⟨v,?_,(live v).mp ?_⟩
    · rw [ey]
      exact hg
    · rw [ey]
      exact hy
  · rintro ⟨v,hg,hv⟩
    exact ⟨_,hg,(patchBase_spec _ _).mpr ((patch_points C.x C.full C.E C.rel _).mpr
      ⟨v,fun _ => rfl⟩),(live v).mpr hv⟩

#print axioms seed23Domain_spec
end Q473Plus.Effect.FiniteProof.Project19
