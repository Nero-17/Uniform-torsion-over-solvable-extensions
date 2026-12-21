import Q473SamplesParsedPoolOrdered
import SearchCode

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

open scoped Classical
theorem Stage.b06_parsed_bound (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    {α : Type} [DecidableEq α] [Encodable α]
    (verify : α → Instruction α → ℕ → Bool)
    (occ : α → ℕ → Prop)
    (safe : ∀ x u t, verify x u t = true → ∀ k, occ x k → sampleCheck occ k u)
    (tag : Option (Fin n) → α)
    (root : ∀ i k, (s.actualLabels h (some i)).family.occurs k → occ (tag i) k)
    (trees : ∀ i, ∃ d, Derives (readPlans (parseCode verify)) (tag i, d))
    (m : ℕ) (hm : a.family.occurs m) :
    m ≤ max (Finset.univ.sup (fun i : Fin n =>
      (FiniteProof.bound (readPlans (parseCode verify)) (tag (some i)) (trees (some i))).val))
      (FiniteProof.bound (readPlans (parseCode verify)) (tag none) (trees none)).val := by
  apply le_max_iff.mpr
  by_cases small : m ≤ Finset.univ.sup (fun i : Fin n =>
      (FiniteProof.bound (readPlans (parseCode verify)) (tag (some i)) (trees (some i))).val)
  · exact Or.inl small
  obtain ⟨_, _, _, _, _, _, _, _, bound⟩ :=
    s.samples_parsed_pool_ordered h avoid verify occ safe tag root trees m hm (lt_of_not_ge small)
  exact Or.inr bound

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
