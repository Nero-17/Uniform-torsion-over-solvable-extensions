import SamplesZeroParsedPoints

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K}

theorem Stage.zero_finite_pool (s : Stage a 0) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W 0,
      z ≫ a.family.powers.q 0 ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V 0)
    {α : Type} [DecidableEq α] [Encodable α]
    (verify : α → Instruction α → ℕ → Bool)
    (occ : α → ℕ → Prop)
    (safe : ∀ x u t, verify x u t = true → ∀ k, occ x k → sampleCheck occ k u)
    (tag : Option (Fin 0) → α)
    (root : ∀ k, (s.actualLabels h (some none)).family.occurs k → occ (tag none) k)
    (tree : ∃ d, Derives (readPlans (parseCode verify)) (tag none, d))
    {b : Spec (CommRingCat.of K) ⟶ a.family.B}
    (hb : a.family.valid b) (pool : Finset (a.family.points b)) :
    (a.family.powers.basePart s.V).valid b ∧
    occ (tag none) 0 ∧
    (s.actualLabels h (some none)).family.occurs pool.card ∧
    occ (tag none) pool.card ∧
    pool.card ≤ (FiniteProof.bound (readPlans (parseCode verify)) (tag none) tree).val := by
  classical
  obtain ⟨_, _, valid, empty⟩ := s.zero_empty_pool h avoid hb
  let enumerate : Fin pool.card ≃ ↥pool :=
    (Fintype.equivFinOfCardEq (show Fintype.card ↥pool = pool.card by simp)).symm
  let points : Fin pool.card ↪ a.family.points b :=
    ⟨fun i => (enumerate i).val, fun _ _ he => enumerate.injective (Subtype.ext he)⟩
  obtain ⟨_, _, _, actual, hit, bound⟩ :=
    s.zero_parsed_points_ordered h avoid verify occ safe tag root tree points hb
  exact ⟨valid, root 0 empty, actual, hit, bound⟩

#print axioms Stage.zero_finite_pool
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
