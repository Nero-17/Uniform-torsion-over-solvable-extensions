import SamplesEmitChildren
import SearchSeed

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Machine
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

theorem seed_emit_root {K : Type} [Field K] [Encodable K] [DecidableEq K]
    {a : Ranked K} {n : ℕ} (C : SeedAtlas a n) (j : ℕ)
    (h : (seedStage a n C.D C.chart C.x j).Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ (seedStage a n C.D C.chart C.x j).V n)
    {α : Type} [DecidableEq α] [Encodable α]
    (verify : α → Instruction α → ℕ → Bool)
    (occ : α → ℕ → Prop)
    (safe : ∀ x u t, verify x u t = true → ∀ k, occ x k → sampleCheck occ k u)
    (tag : Option (Fin n) → α)
    (root : ∀ i k, ((seedStage a n C.D C.chart C.x j).actualLabels h (some i)).family.occurs k →
      occ (tag i) k)
    (u : Option (Fin n) → Instruction α) (t : Option (Fin n) → ℕ)
    (yes : ∀ i, verify (tag i) (u i) (t i) = true)
    (below : ∀ i y, y ∈ (plans (u i)).flatMap support →
      ∃ d, Derives (readPlans (parseCode verify)) (y,d)) :
    ∃ trees : ∀ i, ∃ d, Derives (readPlans (parseCode verify)) (tag i,d),
      ∀ m, a.family.occurs m →
        m ≤ Finset.univ.sup (fun i =>
          (FiniteProof.bound (readPlans (parseCode verify)) (tag i) (trees i)).val) := by
  exact (seedStage a n C.D C.chart C.x j).samples_emit_children h avoid verify occ
    safe tag root u t yes below

#print axioms seed_emit_root
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
