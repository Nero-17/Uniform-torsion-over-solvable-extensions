import AtlasSectionLive19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
theorem propagate_nonzero19 {I F : Type*} [Field F]
    (t h a : I → F) (ht : ∀ i, t i ≠ 0) (hh : ∀ i, h i ≠ 0)
    (e : ℕ) (i₀ : I) (ha : a i₀ ≠ 0)
    (eq : ∀ j, a j * h j = a i₀ * h i₀ * (t j / t i₀) ^ e) :
    (∀ j, a j ≠ 0) ∧
      ∀ i j, a j * h j = a i * h i * (t j / t i) ^ e := by
  constructor
  · intro j hj
    have hn := mul_ne_zero (mul_ne_zero ha (hh i₀))
      (pow_ne_zero e (div_ne_zero (ht j) (ht i₀)))
    apply hn
    rw [← eq j, hj, zero_mul]
  · intro i j
    rw [eq j, eq i, mul_assoc (a i₀ * h i₀), ← mul_pow]
    have hr : t i / t i₀ * (t j / t i) = t j / t i₀ := by
      field_simp [ht i, ht i₀]
    rw [hr]

theorem section_generic_coefficients19
    {F I : Type*} [Field F] (t h : I → F)
    (ht : ∀ i, t i ≠ 0) (hh : ∀ i, h i ≠ 0)
    (s : F) (hs : s ≠ 0) (e : ℕ) :
    let a := fun i => s * (t i) ^ e / h i
    (∀ i, a i ≠ 0) ∧
    (∀ i j, a j * h j = a i * h i * (t j / t i) ^ e) := by
  intro a
  constructor
  · intro i
    exact div_ne_zero (mul_ne_zero hs (pow_ne_zero e (ht i))) (hh i)
  · intro i j
    dsimp only [a]
    rw [div_mul_cancel₀ _ (hh j), div_mul_cancel₀ _ (hh i), div_pow]
    field_simp [ht i]
#print axioms propagate_nonzero19
#print axioms section_generic_coefficients19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
