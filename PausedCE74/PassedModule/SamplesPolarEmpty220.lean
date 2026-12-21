import SamplesActualChildren219

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry GeometricFamily GeometricFamily.Ranked
open GeometricFamily.Ranked.ChildTags Q473Plus.Effect.Machine

theorem polarEmpty220 {K : Type} [Field K] {d : Ranked K} {N m : ℕ}
    (s : Stage d N) (h : s.Valid) (cost : Option (Fin N) → ℕ)
    {b : Spec (CommRingCat.of K) ⟶ d.family.B} (e : Fin m ≃ d.family.points b)
    (empty : ¬ d.family.powers.good s.V e.toEmbedding [] →
      (s.actualLabels h (some none)).family.occurs m ∧ m ≤ cost none) :
    (m = 0 → ¬ cost none < m) ∧
    (cost none < m → d.family.powers.good s.V e.toEmbedding [] ∧
      ∃ x : d.family.points b, (e.symm x).val = 0) := by
  constructor
  · intro hz
    rw [hz]
    exact Nat.not_lt_zero _
  · intro big
    have pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) big
    refine ⟨?_,e ⟨0,pos⟩,by simp⟩
    by_contra bad
    exact (not_le_of_gt big) (empty bad).2

#print axioms polarEmpty220
end Q473Plus.Effect.Payload
