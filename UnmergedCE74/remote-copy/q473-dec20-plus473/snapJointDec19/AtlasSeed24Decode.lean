import AtlasSeed23Link
namespace Q473Plus.Effect.FiniteProof.Project19
open Payload hiding holds
open CategoryTheory AlgebraicGeometry Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option synthInstance.maxSize 5200
variable {K Ω : Type} [Field K] [DecidableEq K] [Encodable K]
    [Field Ω] [Algebra K Ω] {a : Ranked K} {n p : ℕ} (C : SeedAtlas a n)
    (k : ℕ) (link : Query K (Fin C.m ⊕ Fin p))

theorem seed24Decode (chart : Query K (Fin p))
    (point : (Fin p → Ω) → ↥(a.family.powers.W n) → Prop)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (read : ∀ x t, holds id chart x → point x t →
      ∃ z : Spec (CommRingCat.of Ω) ⟶ a.family.powers.W n,
        z (IsLocalRing.closedPoint Ω) = t ∧
        z ≫ (a.family.powers.q n ≫ a.family.t) =
          Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ∧
        ∀ v : C.R →ₐ[K] Ω,
          holds id link (Sum.elim (fun j => v (C.x j)) x) ↔ Payload.chartPoint C.chart v = z) :
    ∀ x t, holds id chart x → point x t →
      (holds id (seed23Domain C k link) x ↔ t ∈ (seedStage a n C.D C.chart C.x k).V n) := by
  intro x t hx ht
  obtain ⟨z,rfl,hz,spec⟩ := read x t hx ht
  exact seed23Link_domain C k link base x z hz spec

#print axioms seed24Decode
end Q473Plus.Effect.FiniteProof.Project19
