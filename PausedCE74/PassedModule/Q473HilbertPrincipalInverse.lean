import AtlasStrat23Support
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open MvPolynomial
variable {K B T : Type} [Field K]

theorem hilbertPrincipalInverse473 (E : List (MvPolynomial (B ⊕ T) K))
    (g : MvPolynomial (B ⊕ T) K) :
    let q := Ideal.Quotient.mk (chartIdeal E g)
    q (X none) * q (rename some g) = 1 ∧ IsUnit (q (rename some g)) ∧
      ∀ z, z * q (rename some g) = 1 → z = q (X none) := by
  intro q
  have h : q (X none) * q (rename some g) = 1 := by
    rw [← map_mul, ← map_one q, ← sub_eq_zero, ← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (Set.mem_insert _ _)
  refine ⟨h, ⟨⟨q (rename some g), q (X none), (mul_comm _ _).trans h, h⟩, rfl⟩, ?_⟩
  intro z hz
  calc
    z = z * (q (X none) * q (rename some g)) := by rw [h, mul_one]
    _ = q (X none) * (z * q (rename some g)) := mul_left_comm _ _ _
    _ = q (X none) := by rw [hz, mul_one]

#print axioms hilbertPrincipalInverse473
end Q473Plus.Effect.FiniteProof.Strat23Support
