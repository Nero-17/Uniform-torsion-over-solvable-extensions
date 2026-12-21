import Mathlib

namespace Q473Plus.Effect.Payload
open MvPolynomial

theorem polarSpanOne314 {M : Type} [Field M] {a n : ℕ}
    (I : Ideal (MvPolynomial (Fin a) M))
    (v : Fin n → MvPolynomial (Fin a) M) (c : Fin n → M)
    (h : 1 - ∑ i, c i • v i ∈ I) :
    (1 : MvPolynomial (Fin a) M ⧸ I) ∈
      Submodule.span M (Set.range (fun i => Ideal.Quotient.mk I (v i))) := by
  have hz : Ideal.Quotient.mkₐ M I (1 - ∑ i, c i • v i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [map_sub, map_one, map_sum] at hz
  rw [sub_eq_zero.mp hz]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

#print axioms polarSpanOne314
end Q473Plus.Effect.Payload
