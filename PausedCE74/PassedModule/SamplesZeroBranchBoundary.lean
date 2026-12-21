import SamplesZeroEmptyChecked
import SamplesNoValidBase

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K}

theorem seed_zero_branch_boundary (C : SeedAtlas a 0) (i : ℕ) :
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
      ((∀ k, ¬ a.family.occurs k) ∨
        ∃ (b : Spec (CommRingCat.of K) ⟶ a.family.B) (_ : a.family.valid b)
          (points : Fin 0 ↪ a.family.points b),
          (¬ a.family.powers.good s.V points []) ∧
          (a.family.powers.basePart s.V).valid b ∧
          (s.actualLabels h (some none)).family.occurs 0 ∧ occ tag 0) ∧
      ∀ k, a.family.occurs k →
        (s.actualLabels h (some none)).family.occurs k ∧ occ tag k ∧
        k ≤ (FiniteProof.bound (readPlans (parseCode verify)) tag tree).val := by
  intro s h avoid α dec enc verify occ safe tag root tree
  by_cases existsBase : ∃ b : Spec (CommRingCat.of K) ⟶ a.family.B, a.family.valid b
  · obtain ⟨b,hb⟩ := existsBase
    obtain ⟨points,bad,valid,hit,_⟩ :=
      seed_zero_empty_checked C i h avoid verify occ safe tag root tree hb
    have actual := (s.emptyPrefix_actualBase h hb points bad).2
    refine ⟨Or.inr ⟨b,hb,points,bad,valid,actual,hit⟩, ?_⟩
    rintro k ⟨y,hy,⟨sample⟩⟩
    obtain ⟨failAtRoot,_,tagged,bound⟩ :=
      seed_zero_tree_checked C i h avoid verify occ safe tag root tree hy sample
    exact ⟨(s.emptyPrefix_actualBase h hy sample failAtRoot).2, tagged, bound⟩
  · have noneOccur := no_valid_base_no_occurs a.family
      (fun b hb => existsBase ⟨b,hb⟩)
    exact ⟨Or.inl noneOccur, fun k hk => (noneOccur k hk).elim⟩

#print axioms seed_zero_branch_boundary
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
