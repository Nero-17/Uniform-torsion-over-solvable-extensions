import Mathlib

namespace Q473Plus.Effect.Payload
open MvPolynomial

theorem polarSpanRows312 {M : Type} [Field M] {a n : ℕ}
    (I : Ideal (MvPolynomial (Fin a) M)) (v : Fin n → MvPolynomial (Fin a) M)
    (c : Fin n → Fin a → Fin n → M)
    (rel : ∀ i j, v i * X j - ∑ k, c i j k • v k ∈ I) :
    ∀ i j, Ideal.Quotient.mk I (v i) * Ideal.Quotient.mk I (X j) ∈
      Submodule.span M (Set.range (fun k => Ideal.Quotient.mk I (v k))) := by
  intro i j
  have h := (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr (rel i j)
  rw [map_sub, map_mul, sub_eq_zero] at h
  rw [h]
  change Ideal.Quotient.mkₐ M I (∑ k, c i j k • v k) ∈ _
  rw [map_sum]
  apply Submodule.sum_mem
  intro k _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

#print axioms polarSpanRows312
end Q473Plus.Effect.Payload
