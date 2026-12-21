import SamplesZeroSeedChecked

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K}

theorem seed_zero_empty_checked (C : SeedAtlas a 0) (i : ℕ) :
    let s := seedStage a 0 C.D C.chart C.x i
    ∀ (h : s.Valid)
      (_ : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W 0,
        z ≫ a.family.powers.q 0 ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V 0)
      {α : Type} [DecidableEq α] [Encodable α]
      (verify : α → Instruction α → ℕ → Bool) (occ : α → ℕ → Prop)
      (_ : ∀ x u t, verify x u t = true → ∀ k, occ x k → sampleCheck occ k u)
      (tag : α)
      (_ : ∀ k, (s.actualLabels h (some none)).family.occurs k → occ tag k)
      (tree : ∃ d, Derives (readPlans (parseCode verify)) (tag, d))
      {b : Spec (CommRingCat.of K) ⟶ a.family.B} (_ : a.family.valid b),

      ∃ points : Fin 0 ↪ a.family.points b,
        (¬ a.family.powers.good s.V points []) ∧
        (a.family.powers.basePart s.V).valid b ∧ occ tag 0 ∧
        0 ≤ (FiniteProof.bound (readPlans (parseCode verify)) tag tree).val := by
  intro s h avoid α dec enc verify occ safe tag root tree b hb
  let points : Fin 0 ↪ a.family.points b :=
    ⟨fun j => Fin.elim0 j, fun j _ _ => Fin.elim0 j⟩
  exact ⟨points, seed_zero_tree_checked C i h avoid verify occ safe tag root tree hb points⟩

#print axioms seed_zero_empty_checked
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
