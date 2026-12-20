import Mathlib

namespace Q473Plus.Cad

theorem vol473_common_denominator {D F : Type*} [Fintype D] [Field F] [Algebra ℂ F]
    (R : Subalgebra ℂ F) (b : D → F)
    (fractions : ∀ i, ∃ p q : R, (q : F) ≠ 0 ∧ b i = (p : F) / (q : F)) :
    ∃ q : R, (q : F) ≠ 0 ∧ ∀ i, (q : F) * b i ∈ R := by
  classical
  choose p q hq hb using fractions
  refine ⟨∏ i, q i, ?_, ?_⟩
  · change R.val (∏ i, q i) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hq i
  intro i
  let a := ∏ j ∈ Finset.univ.erase i, q j
  have h : (∏ j, q j) = a * q i :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  rw [h, hb i]
  change (a : F) * (q i : F) * ((p i : F) / (q i : F)) ∈ R
  rw [mul_assoc, mul_div_cancel₀ _ (hq i)]
  exact R.mul_mem a.property (p i).property

theorem vol473_vanish_on_pole {F : Type*} [Field F] [Algebra ℂ F]
    (R : Subalgebra ℂ F) (q a : R) (hq : (q : F) ≠ 0)
    (zero : Ideal.Quotient.mk (Ideal.span {q}) a = 0) :
    (a : F) / (q : F) ∈ R := by
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp zero)
  rw [hu]
  change (q : F) * (u : F) / (q : F) ∈ R
  rw [mul_div_cancel_left₀ _ hq]
  exact u.property

end Q473Plus.Cad
