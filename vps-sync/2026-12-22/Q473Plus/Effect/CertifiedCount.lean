import Q473Plus.Effect.DirectCount
import Q473Plus.Effect.SeedAtlasWitness
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] [Encodable K] [DecidableEq K]
  (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
  (finiteCheck : Subtype (generated root (atlasChild A)) → ℕ → Bool)
  (cert : Subtype (generated root (atlasChild A)) → ℕ → ℕ → ℕ → Bool)

def projectionTrial (a : Subtype (generated root (atlasChild A))) (n u v : ℕ) : Bool :=
  atlasTest A a.val n u && cert a n u v

theorem certified_count
    (finiteSound : ∀ a d, finiteCheck a d = true → ∀ b, a.val.family.valid b →
      Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤ d)
    (avoid : ∀ a n u v, atlasTest A a.val n u = true → cert a n u v = true →
      ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W n,
        z ≫ a.val.family.powers.q n ≫ a.val.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ (atlasStage A a.val n u).V n)
    (branches : ∀ a, 0 < a.val.r → 0 < a.val.d →
      (∃ d, finiteCheck a d = true) ∨ ∃ n u v, atlasTest A a.val n u = true ∧ cert a n u v = true)
    (a : Subtype (generated root (atlasChild A))) {b : Spec (CommRingCat.of K) ⟶ a.val.family.B}
    (hb : a.val.family.valid b) :
    let P := generated root (atlasChild A)
    let read := directRead root (atlasChild A)
    let verify := directVerify root (atlasChild A) finiteCheck (projectionTrial root A cert)
    ∃ found : ∀ x, ∃ i, Candidate.accepts (measure P) read verify x i = true,
      Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤
        countFamilies (measure P) (Candidate.searched (measure P) read verify found) a := by
  refine direct_count root (atlasChild A) finiteCheck (projectionTrial root A cert) finiteSound
    ?_ ?_ a hb
  · intro x n u v h
    obtain ⟨ok,yes⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨drop,base,fib⟩ := geometricChild_spec (atlasStage A) (atlasTest A)
      (atlasStage_sound A) x.val n u ok
    exact ⟨drop,(atlasStage A x.val n u).V,base,fib,avoid x n u v ok yes⟩
  · intro x hr hd
    simpa only [projectionTrial,Bool.and_eq_true_iff] using branches x hr hd
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
