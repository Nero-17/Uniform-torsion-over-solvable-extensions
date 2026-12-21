import SamplesFibreThreshold67

namespace Q473Plus.Effect.FiniteProof
open Machine Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open Payload.GeometricFamily.Ranked.ChildTags CategoryTheory AlgebraicGeometry

theorem fibreIndexDichotomy90 {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (cost : Fin n → ℕ)
    (fc : ∀ i k, (s.actualLabels h (some (some i))).family.occurs k → k ≤ cost i)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    : (∃ i : Fin n, k ≤ cost i) ∨
      ((∀ l : ℕ, l ≤ n → ∀ u : Fin l → Fin k,
          ¬ a.family.powers.good s.V points (List.ofFn (fun j => (u j).val)).reverse) ∧
        (a.family.powers.basePart s.V).valid b ∧
        (a.family.powers.basePart s.V).occurs k ∧
        (s.actualLabels h (some none)).family.occurs k) := by
  by_cases hit : ∃ i : Fin n, k ≤ cost i
  · exact Or.inl hit
  right
  have large : ∀ i : Fin n, cost i < k :=
    fun i => lt_of_not_ge (fun le => hit ⟨i, le⟩)
  obtain ⟨down, valid, actual⟩ := fibreThreshold67 s h avoid cost fc points hb large
  exact ⟨fun l hl u => down _ (by simpa using hl), valid, ⟨b, valid, ⟨points⟩⟩, actual⟩

#print axioms fibreIndexDichotomy90
end Q473Plus.Effect.FiniteProof
