import AtlasSeed24Single
import AtlasSeed24Terminal
namespace Q473Plus.Effect.FiniteProof.Project19
open Payload hiding holds
open CategoryTheory AlgebraicGeometry Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1600000
variable {K Ω : Type} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
  [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {a : Ranked K} {n p : ℕ}

theorem seed24Witness (C : SeedAtlas a n) (i : ℕ)
    (link : Query K (Fin C.m ⊕ Fin p)) (q : Query K (Fin C.m))
    (cover : ∀ (y : Fin C.m → Ω) z, chartPoint C y z →
      z ∈ (seedStage a n C.D C.chart C.x i).V n → holds id q y)
    (point : ∀ x : Fin p → Ω, (∃ y, holds id link (Sum.elim y x)) →
      (Spec (CommRingCat.of Ω) ⟶ a.family.powers.W n))
    (sound : ∀ x y (h : holds id link (Sum.elim y x)),
      ∃ v : C.R →ₐ[K] Ω, Payload.chartPoint C.chart v = point x ⟨y,h⟩ ∧
        ∀ j, v (C.x j) = y j) :
    (∀ (x : Fin p → Ω) y z, holds id link (Sum.elim y x) →
       holds id link (Sum.elim z x) → y = z) ∧
    (∀ x : Fin p → Ω, holds id (seed23Domain C i link) x →
      ∃ v : C.R →ₐ[K] Ω, ∃ h : holds id link (Sum.elim (fun j => v (C.x j)) x),
        Payload.chartPoint C.chart v = point x ⟨_,h⟩ ∧
        point x ⟨_,h⟩ (IsLocalRing.closedPoint Ω) ∈ (seedStage a n C.D C.chart C.x i).V n ∧
        holds id (seed23LinkGraph C i link) (Sum.elim (fun j => v (C.x j)) x)) ∧
    holds id (totalQuery (seed23Domain C i link) (seed23LinkGraph C i link))
      (Empty.elim : Empty → Ω) ∧
    holds id (fibreLeaf 1 (seed23LinkGraph C i link) 1) (Empty.elim : Empty → Ω) ∧
    holds id (outsideQuery (seed23LinkGraph C i link) (.both (patchBase C.E) q))
      (Empty.elim : Empty → Ω) := by
  have single := seed24Single C link point sound
  refine ⟨single,?_,seed24Terminal C i link q cover single⟩
  intro x hx
  obtain ⟨v,hv,mem⟩ := (seed23Domain_spec C i link x).mp hx
  obtain ⟨w,hw,coords⟩ := sound x _ hv
  have eq : w = v := by
    apply AlgHom.ext_of_adjoin_eq_top C.full
    rintro _ ⟨j,rfl⟩
    exact coords j
  subst w
  refine ⟨v,hv,hw,?_,?_⟩
  · rw [← hw]
    exact mem
  · rw [seed23LinkGraph,holds,holds_rename]
    exact ⟨hx,hv⟩

#print axioms seed24Witness
end Q473Plus.Effect.FiniteProof.Project19
