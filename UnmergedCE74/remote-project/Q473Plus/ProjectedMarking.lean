import Q473Plus.LevelProduct
namespace Q473Plus.Cad
open MvPolynomial
variable {R L G : Type} [CommRing R] [Algebra ℚ R] [Field L] [Algebra ℚ L]
theorem localEvaluation_restrict {a : R → L} {f : R} (y : Localization.Away f →ₐ[ℚ] L)
    (he : ∀ r, y r = localEvaluation f a r) : ∀ r, y (algebraMap R _ r) = a r := by
  by_cases h : ∃ t : Localization.Away f →ₐ[ℚ] L, ∀ r, t (algebraMap R _ r) = a r
  · obtain ⟨t,ht⟩ := h
    intro r
    rw [he,localEvaluation_apply _ _ _ ht,ht]
  have e := he 1
  rw [map_one,localEvaluation,dite_eq_right h] at e
  exact (one_ne_zero e).elim

theorem local_product_coordinates {a : R → L} {w : G → L} {f : MvPolynomial G R}
    (y : Localization.Away f →ₐ[ℚ] L)
    (he : ∀ r, y r = localEvaluation f (polynomialValue a w) r) :
    (∀ r, y (algebraMap (MvPolynomial G R) _ (C r)) = a r) ∧
    (∀ t, y (algebraMap (MvPolynomial G R) _ (X t)) = w t) := by
  have h := localEvaluation_restrict y he
  by_cases ha : ∃ t : R →ₐ[ℚ] L, ∀ r, a r = t r
  · obtain ⟨t,ht⟩ := ha
    obtain ⟨z,hz,hX,hC⟩ := polynomialValue_algHom t w
    rw [funext ht] at h ⊢
    exact ⟨fun r => by rw [h,hz,hC],fun i => by rw [h,hz,hX]⟩
  have e := h 1
  rw [map_one,map_one,polynomialValue,dite_eq_right ha] at e
  exact (one_ne_zero e).elim
end Q473Plus.Cad
