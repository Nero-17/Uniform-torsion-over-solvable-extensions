import SamplesZeroBranchBoundary

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K}

theorem seed_zero_canonical_count (C : SeedAtlas a 0) (i : ℕ) :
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
      (tree : ∃ d, Derives (readPlans (parseCode verify)) (tag, d)),

      (¬ a.family.occurs 0 → ∀ k, ¬ a.family.occurs k) ∧
      (a.family.occurs 0 → (s.actualLabels h (some none)).family.occurs 0 ∧ occ tag 0) ∧
      (∀ (b : Spec (CommRingCat.of K) ⟶ a.family.B), a.family.valid b →
        ∀ pool : Finset (a.family.points b),
          pool.card ≤ (FiniteProof.bound (readPlans (parseCode verify)) tag tree).val) := by
  intro s h avoid α dec enc verify occ safe tag root tree
  obtain ⟨branches,transfer⟩ :=
    seed_zero_branch_boundary C i h avoid verify occ safe tag root tree
  refine ⟨?_, fun zero => ⟨(transfer 0 zero).1, (transfer 0 zero).2.1⟩, ?_⟩
  · intro hz
    rcases branches with empty | ⟨b,hb,points,_⟩
    · exact empty
    · exact (hz ⟨b,hb,⟨points⟩⟩).elim
  · intro b hb pool
    classical
    let enumerate : Fin pool.card ≃ ↥pool :=
      (Fintype.equivFinOfCardEq (show Fintype.card ↥pool = pool.card by simp)).symm
    let points : Fin pool.card ↪ a.family.points b :=
      ⟨fun j => (enumerate j).val, fun _ _ he => enumerate.injective (Subtype.ext he)⟩
    exact (transfer pool.card ⟨b,hb,⟨points⟩⟩).2.2

#print axioms seed_zero_canonical_count
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
