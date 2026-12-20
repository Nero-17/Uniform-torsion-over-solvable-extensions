import Q473StrataClosureG

namespace Q473Plus.Effect.FiniteProof.Lift19
open Polynomial

theorem c06_specialize_actual_polynomial {R Ω : Type*} [CommRing R] [Field Ω]
    (q : Polynomial R) (φ : R →+* Ω) (hd : φ q.leadingCoeff ≠ 0) :
    ∃ p : Polynomial Ω, p.Monic ∧ p.natDegree = q.natDegree ∧
      (∀ i, φ q.leadingCoeff * p.coeff i = φ (q.coeff i)) ∧
      ∀ y : Ω, p.IsRoot y ↔
        ∑ i ∈ Finset.range (q.natDegree + 1), φ (q.coeff i) * y ^ i = 0 := by
  obtain ⟨p, monic, deg, coeff, ev⟩ :=
    specializeClearedPrimitive21 q.natDegree q.coeff q.leadingCoeff rfl
      (fun _ hi => coeff_eq_zero_of_natDegree_lt hi) φ hd
  refine ⟨p, monic, deg, coeff, ?_⟩
  intro y
  change p.eval y = 0 ↔ _
  simp only [← ev y, mul_eq_zero, or_iff_right hd]

end Q473Plus.Effect.FiniteProof.Lift19


