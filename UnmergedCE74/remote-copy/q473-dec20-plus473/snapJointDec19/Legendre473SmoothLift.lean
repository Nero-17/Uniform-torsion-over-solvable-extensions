import Mathlib

open MvPolynomial

namespace Legendre473

private theorem squareZeroTaylor {B : Type} [CommRing B] [Algebra ℚ B]
    (g : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] B) (e b c : B) (he : e ^ 2 = 0)
    (p : MvPolynomial (Fin 2) ℚ) :
    aeval (fun i : Fin 2 => g (X i) - e * (if i = 0 then b else c)) p =
      g p - e * (b * g (pderiv 0 p) + c * g (pderiv 1 p)) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.algHom_C, pderiv_C]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p i hp =>
    rw [map_mul, hp, aeval_X, map_mul, pderiv_mul, pderiv_mul]
    fin_cases i
    · simp [Pi.single_apply]
      linear_combination b * (b * g (pderiv 0 p) + c * g (pderiv 1 p)) * he
    · simp [Pi.single_apply]
      linear_combination c * (b * g (pderiv 0 p) + c * g (pderiv 1 p)) * he

theorem smooth_of_bezout (f : MvPolynomial (Fin 2) ℚ)
    (h : ∃ a b c : MvPolynomial (Fin 2) ℚ,
      a * f + b * pderiv 0 f + c * pderiv 1 f = 1) :
    Algebra.Smooth ℚ (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {f}) := by
  obtain ⟨a, b, c, habc⟩ := h
  refine ⟨?_, Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton f)⟩
  apply Algebra.FormallySmooth.of_comp_surjective
  intro B _ _ I hI φ
  let π := Ideal.Quotient.mkₐ ℚ (Ideal.span {f})
  let q := Ideal.Quotient.mkₐ ℚ I
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.comp_surjective ℚ
    (MvPolynomial (Fin 2) ℚ) I hI (φ.comp π)
  have hf : π f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton f))
  have hz : q (g f) = 0 := by
    change (q.comp g) f = 0
    rw [show q.comp g = φ.comp π from hg, AlgHom.comp_apply, hf, map_zero]
  have hm : g f ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hz
  have hs : g f ^ 2 = 0 := by
    have hx : g f ^ 2 ∈ I ^ 2 := by
      rw [pow_two, pow_two]
      exact Ideal.mul_mem_mul hm hm
    rw [hI] at hx
    exact hx
  let G : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] B :=
    aeval (fun i : Fin 2 => g (X i) - g f * (if i = 0 then g b else g c))
  have hG : G f = 0 := by
    have ht := congrArg g habc
    simp only [map_add, map_mul, map_one] at ht
    dsimp only [G]
    rw [squareZeroTaylor g (g f) (g b) (g c) hs]
    linear_combination g a * hs - g f * ht
  have hk : ∀ p ∈ Ideal.span {f}, G p = 0 := by
    intro p hp
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul, hG, zero_mul]
  refine ⟨Ideal.Quotient.liftₐ _ G hk, ?_⟩
  apply AlgHom.ext
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℚ (Ideal.span {f}) x
  have hcomp : q.comp G = q.comp g := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, G, aeval_X, map_sub, map_mul, hz, zero_mul, sub_zero]
  change q (G p) = φ (π p)
  exact DFunLike.congr_fun (hcomp.trans hg) p

end Legendre473
