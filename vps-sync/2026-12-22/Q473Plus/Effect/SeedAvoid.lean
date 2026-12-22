import Q473Plus.Effect.RealizedTarget
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}
theorem seed_avoid (C : SeedAtlas a n)
    (U : Set ↥(a.family.powers.W n)) (op : IsOpen U) (ne : U.Nonempty)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ → z (IsLocalRing.closedPoint K) ∉ U) :
    ∃ i, seedValid C.x C.E C.rel i = true ∧
      let s := seedStage a n C.D C.chart C.x i
      s.Valid ∧ s.V n ⊆ U ∧
      ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
        z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ → z (IsLocalRing.closedPoint K) ∉ s.V n := by
  letI := C.smooth
  letI := C.irrBase
  letI := C.openChart
  obtain ⟨p,hp,sub⟩ := smaller_patch C.chart C.x C.full U op (by
    obtain ⟨_,hu,z,rfl⟩ := C.dense.inter_open_nonempty _ op ne
    exact ⟨z,hu⟩)
  obtain ⟨read,test⟩ := seedStage_encode a n C.D C.chart C.x C.E C.rel p
  have ok : seedValid C.x C.E C.rel (Encodable.encode p) = true := by
    rwa [test,livePatch_iff C.chart]
  refine ⟨Encodable.encode p,ok,seedStage_valid a n C.D C.chart C.x C.E C.rel
    C.hr C.hd C.dim C.bound C.irr C.fib _ ok,read ▸ ?_,?_⟩
  · exact sub
  · intro z hz mem
    exact avoid z hz (sub (read ▸ mem))
#print axioms seed_avoid
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
