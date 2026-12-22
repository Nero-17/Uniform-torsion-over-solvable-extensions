import Q473Plus.Effect.HyperplaneQuery

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {Ω : Type} [Field Ω] {r : ℕ}

theorem linear_cover_identity (M : (Matrix (Fin r) (Fin r) Ω)ˣ) (j : Fin r) :
    (∑ i, C ((M⁻¹).val j i) * (∑ u, C (M.val i u) * (X u : MvPolynomial (Fin r) Ω))) =
      X j := by
  simp only [Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply]
  simp [Matrix.one_apply]

theorem linear_cover_span {A : Type*} [CommRing A]
    (π : MvPolynomial (Fin r) Ω →+* A) (j : Fin r) (hj : π (X j) = 1)
    (M : (Matrix (Fin r) (Fin r) Ω)ˣ) :
    Ideal.span (Set.range fun i => π (∑ u, C (M.val i u) * X u)) = ⊤ := by
  apply top_unique
  intro x _
  rw [← mul_one x]
  apply Ideal.mul_mem_left
  rw [← hj, ← linear_cover_identity M j, map_sum]
  apply Ideal.sum_mem
  intro i _
  rw [map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem normalized_linear_cover {R I k : Type} [Field k] [Algebra k Ω] {l : ℕ}
    (c : R → k) (one : R) (hc : c one = 1)
    (a : Fin l → Formula (R ⊕ I) (Fin r)) (y : I → Ω) (j : Fin r)
    (M : (Matrix (Fin r) (Fin r) Ω)ˣ) :
    let E := equations (familyCoeff c y) (normalizedEquations (.inl one) a j)
    Ideal.span (Set.range fun i =>
      Ideal.Quotient.mk E (∑ u, C (M.val i u) * X u)) = ⊤ := by
  let E := equations (familyCoeff c y) (normalizedEquations (.inl one) a j)
  refine linear_cover_span (Ideal.Quotient.mk E) j ?_ M
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk E), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  have mem : ((normalizedEquations (.inl one) a j 0).poly (familyCoeff c y)) ∈ E :=
    Ideal.subset_span ⟨0, rfl⟩
  simpa [normalizedEquations, Formula.poly, familyCoeff, Function.comp_def, hc] using mem

end Q473Plus.Effect.Atlas.Query

