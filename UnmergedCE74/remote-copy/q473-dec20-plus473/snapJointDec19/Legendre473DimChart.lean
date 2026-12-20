import Legendre473GlueBase

noncomputable section
namespace Q473.Legendre473
open MvPolynomial
open scoped nonZeroDivisors

theorem chart_dim (b : Bool) : ringKrullDim (Chart b) = 1 := by
  have nd : ¬ (X 0 : MvPolynomial (Fin 2) ℚ) ∣ equation b := by
    rintro ⟨g, hg⟩
    have h := congrArg (eval (fun i : Fin 2 => if i = 0 then (0 : ℚ) else 1)) hg
    cases b <;> simp [equation] at h
  have ne : equation b ≠ 0 := fun h => nd (by rw [h]; exact dvd_zero _)
  apply le_antisymm
  · apply ENat.WithBot.add_le_add_one_right_iff.mp
    refine (ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_iff_ne_zero.mpr ne)).trans ?_
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    norm_num [Nat.card_eq_fintype_card]
  · have hx : x b ∈ (Chart b)⁰ := by
      apply mem_nonZeroDivisors_iff_left.mpr
      intro z hz
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
      change Ideal.Quotient.mk (Ideal.span {equation b}) (X 0 * p) = 0 at hz
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hz ⊢
      obtain ⟨q, hq⟩ := hz
      have hp : Prime (X 0 : MvPolynomial (Fin 2) ℚ) := MvPolynomial.X_prime (i := 0)
      obtain ⟨r, rfl⟩ := (hp.dvd_or_dvd (show X 0 ∣ equation b * q from
        ⟨p, hq.symm⟩)).resolve_left nd
      exact ⟨r, mul_left_cancel₀ hp.ne_zero (hq.trans (by ring))⟩
    let f : Chart b →+* ℚ := Ideal.Quotient.lift _ (eval fun _ => (0 : ℚ)) (by
      intro p hp
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      cases b <;> simp [equation])
    have hf : Function.Surjective f := by
      intro t
      exact ⟨chartQuot b (C t), show eval (fun _ : Fin 2 => (0 : ℚ)) (C t) = t from
        by simp⟩
    have h := ringKrullDim_succ_le_of_surjective f hf hx
      (show eval (fun _ : Fin 2 => (0 : ℚ)) (X 0) = 0 by simp)
    simpa [ringKrullDim_eq_zero_of_field] using h

end Q473.Legendre473
