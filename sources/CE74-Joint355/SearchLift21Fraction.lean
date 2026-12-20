import SearchLift21Raw
namespace Q473Plus.Effect.FiniteProof.Lift19

theorem fraction21 {V K S L : Type} [Field K] [CommRing S] [IsDomain S] [Field L]
    [Algebra S L] [IsFractionRing S L] (q : MvPolynomial V K →+* S)
    (hq : Function.Surjective q) (z : L) :
    ∃ A B : MvPolynomial V K, q B ≠ 0 ∧
      z * algebraMap S L (q B) = algebraMap S L (q A) := by
  obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors S) z
  obtain ⟨A, rfl⟩ := hq a
  obtain ⟨B, hB⟩ := hq b.val
  refine ⟨A, B, ?_⟩
  rw [hB]
  exact ⟨nonZeroDivisors.ne_zero b.property, hz⟩

#print axioms fraction21
end Q473Plus.Effect.FiniteProof.Lift19
