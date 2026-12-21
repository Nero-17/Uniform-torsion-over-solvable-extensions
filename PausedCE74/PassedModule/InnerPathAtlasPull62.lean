import InnerPathOpenLift60
import InnerPathCheckedSeed62

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Extend19 Atlas
open Payload.GeometricFamily Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 5200

def InnerPathAtlasCover62 {K : Type} [Field K] (H : GeometricFamily K)
    (target : ℕ → Prop) : Prop :=
  ∃ G : GeometricFamily K, target = G.occurs ∧ G.total = Set.univ ∧ Set.range G.π ⊆ G.base ∧
    ∃ (u : G.B ⟶ H.B) (v : G.X ⟶ H.X), IsOpenImmersion u ∧ IsOpenImmersion v ∧
      u ≫ H.t = G.t ∧ G.π ≫ u = v ≫ H.π ∧ H.base ⊆ Set.range u ∧
      ∀ x ∈ H.total, H.π x ∈ H.base → x ∈ Set.range v

theorem InnerPathAtlasCover62.send {K : Type} [Field K] {H : GeometricFamily K}
    {target : ℕ → Prop} (cover : InnerPathAtlasCover62 H target) :
    ∀ m, 0 < m → H.occurs m → target m := by
  obtain ⟨G,rfl,full,image,u,v,hu,hv,structural,sq,base,total⟩ := cover
  letI := hu
  letI := hv
  exact innerPathFibreLift60 H G full image v
    (innerPathOpenLift60 H G u v structural sq base total)

theorem innerPathAtlasPull62 {K Ω : Type} [Field K] [NumberField K] [DecidableEq K]
    [Encodable K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {a : Ranked K} {n : ℕ} (C : SeedAtlas a n)
    (machine : Nat.Partrec.Code) (solver : Input × ℤ →. Cut)
    (impl : Implements machine solver) (generate : ℕ → Option RawRequest)
    (safe : ∀ v req, generate v = some req → planValid C Ω solver req)
    (k : ℕ) (q : Query K (Fin C.m))
    (ok : runCandidate machine (planInput generate) (compilePlan C generate) k = some q)
    (base : ℕ → Prop) (children : ℕ → ℕ → Prop)
    (charts : ∀ i, seedValid C.x C.E C.rel i = true →
      let s := seedStage a n C.D C.chart C.x i
      s.Valid →
      (∀ (y : Fin C.m → Ω) z, chartPoint C y z → z ∈ s.V n → Atlas.Query.holds id q y) →
      InnerPathAtlasCover62 (a.family.powers.basePart s.V) base ∧
      ∀ j, j < n → InnerPathAtlasCover62 (a.family.powers.fibrePart s.V j) (children j)) :
    ∃ V : ∀ j, Set ↥(a.family.powers.W j),
      (∀ m, 0 < m → (a.family.powers.basePart V).occurs m → base m) ∧
      (∀ j, j < n → ∀ m, 0 < m → (a.family.powers.fibrePart V j).occurs m → children j m) ∧
      (∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
        z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ V n) := by
  obtain ⟨i,test,val,top,off⟩ := innerPathCheckedSeed62 C machine solver impl generate safe k q ok
  obtain ⟨initial,branches⟩ := charts i test val top
  exact ⟨(seedStage a n C.D C.chart C.x i).V,initial.send,
    fun j hj => (branches j hj).send,off⟩

#print axioms innerPathAtlasPull62
end Q473Plus.Effect.FiniteProof
