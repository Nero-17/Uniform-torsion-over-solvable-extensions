import AtlasSeed24Witness
namespace Q473Plus.Effect.FiniteProof.Project19
open Payload hiding holds
open CategoryTheory AlgebraicGeometry Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 1600000
variable {K Ω : Type} [Field K] [DecidableEq K] [Encodable K]
  [Field Ω] [Algebra K Ω] {a : Ranked K} {n p : ℕ}

theorem seed25Link (C : SeedAtlas a n)
    (link : Query K (Fin C.m ⊕ Fin p))
    {R : Type} [CommRing R] [Algebra K R]
    (b : Fin p → R) (full : Algebra.adjoin K (Set.range b) = ⊤)
    (chart : Spec (CommRingCat.of R) ⟶ a.family.powers.W n)
    (base : ∀ (x : Fin p → Ω) y, holds id link (Sum.elim y x) →
      holds id (patchBase C.E) y)
    (matchChart : ∀ (x : Fin p → Ω) (v : C.R →ₐ[K] Ω),
      holds id link (Sum.elim (fun j => v (C.x j)) x) →
      ∃ u : R →ₐ[K] Ω, (∀ j, u (b j) = x j) ∧
        Payload.chartPoint C.chart v = Payload.chartPoint chart u) :
    ∀ (x : Fin p → Ω) y z, holds id link (Sum.elim y x) →
       holds id link (Sum.elim z x) → y = z := by
  have lifts : ∀ (x : Fin p → Ω) y, holds id link (Sum.elim y x) →
      ∃ u : R →ₐ[K] Ω, (∀ j, u (b j) = x j) ∧
      ∃ v : C.R →ₐ[K] Ω, Payload.chartPoint C.chart v = Payload.chartPoint chart u ∧
        ∀ j, v (C.x j) = y j := by
    intro x y h
    obtain ⟨v,hv⟩ := (Payload.patch_points C.x C.full C.E C.rel y).mp
      ((patchBase_spec _ _).mp (base x y h))
    have eq : (fun j => v (C.x j)) = y := funext hv
    obtain ⟨u,hu,e⟩ := matchChart x v (by rw [eq]; exact h)
    exact ⟨u,hu,v,e,hv⟩
  have existsSource : ∀ x : Fin p → Ω, (∃ y, holds id link (Sum.elim y x)) →
      ∃ u : R →ₐ[K] Ω, ∀ j, u (b j) = x j := by
    rintro x ⟨y,h⟩
    obtain ⟨u,hu,_⟩ := lifts x y h
    exact ⟨u,hu⟩
  choose u hu using existsSource
  apply seed24Single C link (fun x h => Payload.chartPoint chart (u x h))
  intro x y h
  obtain ⟨w,hw,v,e,hv⟩ := lifts x y h
  have eq : w = u x ⟨y,h⟩ := by
    apply AlgHom.ext_of_adjoin_eq_top full
    rintro _ ⟨j,rfl⟩
    exact (hw j).trans (hu x ⟨y,h⟩ j).symm
  exact ⟨v,by rw [← eq]; exact e,hv⟩

#print axioms seed25Link
end Q473Plus.Effect.FiniteProof.Project19
