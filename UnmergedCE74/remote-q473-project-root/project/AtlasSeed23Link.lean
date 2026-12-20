import AtlasSeed23Decode
namespace Q473Plus.Effect.FiniteProof.Project19
open CategoryTheory AlgebraicGeometry Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query
open Payload hiding holds
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
variable {K Ω : Type} [Field K] [DecidableEq K] [Encodable K]
    [Field Ω] [Algebra K Ω] {a : Ranked K} {n p : ℕ} (C : SeedAtlas a n)
    (k : ℕ) (link : Query K (Fin C.m ⊕ Fin p))

def seed23LinkGraph : Query K (Fin C.m ⊕ Fin p) :=
  .both (rename Sum.inr (seed23Domain C k link)) link

theorem seed23Link_read
    (point : (Fin p → Ω) → (Spec (CommRingCat.of Ω) ⟶ a.family.powers.W n))
    (spec : ∀ x y, holds id link (Sum.elim y x) ↔
      ∃ v : C.R →ₐ[K] Ω, Payload.chartPoint C.chart v = point x ∧ ∀ j, v (C.x j) = y j)
    (x : Fin p → Ω) (y : Fin C.m → Ω) :
    holds id (seed23LinkGraph C k link) (Sum.elim y x) ↔
      ∃ _ : holds id (seed23Domain C k link) x,
        ∃ v : C.R →ₐ[K] Ω, Payload.chartPoint C.chart v = point x ∧ ∀ j, v (C.x j) = y j := by
  rw [seed23LinkGraph,holds,holds_rename,spec]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun ⟨h,t⟩ => ⟨h,t⟩⟩

theorem seed23Link_domain
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (x : Fin p → Ω) (z : Spec (CommRingCat.of Ω) ⟶ a.family.powers.W n)
    (isOverBase : z ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
    (spec : ∀ v : C.R →ₐ[K] Ω,
      holds id link (Sum.elim (fun j => v (C.x j)) x) ↔ Payload.chartPoint C.chart v = z) :
    holds id (seed23Domain C k link) x ↔
      z (IsLocalRing.closedPoint Ω) ∈ (seedStage a n C.D C.chart C.x k).V n := by
  rw [seed23Domain_spec]
  constructor
  · rintro ⟨v,hv,h⟩
    rw [(spec v).mp hv] at h
    exact h
  · intro h
    have h' := h
    rw [seedStage_top] at h'
    obtain ⟨v,hv,_⟩ := patch_factor (a.family.powers.q n ≫ a.family.t) C.chart base z isOverBase _ h'
    have e : Payload.chartPoint C.chart v = z := hv
    exact ⟨v,(spec v).mpr e,by rw [e]; exact h⟩

#print axioms seed23Link_read
#print axioms seed23Link_domain
end Q473Plus.Effect.FiniteProof.Project19
