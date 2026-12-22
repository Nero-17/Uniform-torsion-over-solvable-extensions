import Q473Plus.Effect.SeedAtlasWitness
import Q473Plus.Effect.SetCheck
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query MvPolynomial
variable {K : Type} [Field K] [Encodable K] [DecidableEq K]
  {a : Ranked K} {n : ℕ} (C : SeedAtlas a n)
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

def principalTest (q : Formula K (Fin C.m)) (base target : Query K (Fin C.m)) : Query K Empty :=
  .all C.m (rename Sum.inl (.imp base (.imp (.atom (.neg (.zero q))) target)))

variable {Ω : Type} [Field Ω] [Algebra K Ω]
  (solve : Query K Empty → Bool) (correct : ∀ q, solve q = true ↔
    Atlas.Query.holds id q (Empty.elim : Empty → Ω))

include correct in
theorem principalTest_iff (q : Formula K (Fin C.m)) (base target : Query K (Fin C.m))
    (U : Set ↥(a.family.powers.W n))
    (point : (Fin C.m → Ω) → ↥(a.family.powers.W n) → Prop)
    (cover : ∀ z ∈ Set.range C.chart, ∃ y, Atlas.Query.holds id base y ∧ point y z)
    (realize : ∀ y, Atlas.Query.holds id base y → ∃ z, point y z)
    (source : ∀ y z, Atlas.Query.holds id base y → point y z →
      (aeval y (q.poly id) ≠ 0 ↔ z ∈ patchOpen C.chart (aeval C.x (q.poly id))))
    (dest : ∀ y z, Atlas.Query.holds id base y → point y z →
      (Atlas.Query.holds id target y ↔ z ∈ U)) :
    solve (principalTest C q base target) = true ↔ patchOpen C.chart (aeval C.x (q.poly id)) ⊆ U := by
  rw [correct,principalTest,Atlas.Query.holds]
  simp only [holds_rename,Atlas.Query.holds,Test.holds]
  constructor
  · intro h z hz
    obtain ⟨y,hy,hp⟩ := cover z (Set.image_subset_range _ _ hz)
    exact (dest y z hy hp).mp (h y hy ((source y z hy hp).mpr hz))
  · intro h y hy hq
    obtain ⟨z,hp⟩ := realize y hy
    exact (dest y z hy hp).mpr (h ((source y z hy hp).mp hq))
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
