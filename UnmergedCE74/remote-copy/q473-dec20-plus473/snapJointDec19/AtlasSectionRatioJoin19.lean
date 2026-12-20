import AtlasSectionPrincipalParameters19
import AtlasSectionFourCharts19
import AtlasSectionReverse
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query MvPolynomial
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
theorem sectionFrameRatio19 {J S : Type} [Field S]
    (h t : J → Sˣ) (a : J → S) (e : ℕ) (i : J) (Δ : J → S)
    (hΔ : ∀ j, Δ j = (t j : S) / (t i : S))
    (ha : ∀ j, a j * (h j : S) = a i * (h i : S) * Δ j ^ e) :
    ∀ j, a j * chartFactor h t (-1, e) i =
      a i * chartFactor h t (-1, e) j := by
  intro j
  have hj := ha j
  rw [hΔ j, div_pow] at hj
  have ht : (t i : S) ^ e ≠ 0 := pow_ne_zero _ (t i).ne_zero
  rw [← mul_div_assoc, eq_div_iff ht] at hj
  have fac (q : J) : chartFactor h t (-1,e) q = (t q : S) ^ e / (h q : S) := by
    unfold chartFactor
    simp [div_eq_mul_inv, mul_comm]
  rw [fac,fac,← mul_div_assoc,← mul_div_assoc,div_eq_div_iff (h i).ne_zero (h j).ne_zero]
  linear_combination hj
theorem frame_ratio_compare19 {S J : Type} [Field S]
    (t t' : J → Sˣ) (c : Sˣ) (h : ∀ j, t' j = c * t j)
    (i : J) (Δ : J → S)
    (hΔ : ∀ j, Δ j = (t j : S) / (t i : S)) :
    ∀ j, Δ j = (t' j : S) / (t' i : S) := by
  intro j
  rw [hΔ j, h j, h i, Units.val_mul, Units.val_mul,
    mul_div_mul_left _ _ c.ne_zero]
theorem sectionClear19 {S J : Type} [Field S] (a num den : J → S)
    (h t : J → Sˣ) (e : ℕ) (i : J)
    (hd : ∀ j, den j ≠ 0) (ha : ∀ j, a j * den j = num j)
    (cross : ∀ j, num j * den i * chartFactor h t (-1,e) i =
      num i * den j * chartFactor h t (-1,e) j) :
    ∀ j, a j * chartFactor h t (-1,e) i = a i * chartFactor h t (-1,e) j := by
  intro j
  apply mul_right_cancel₀ (mul_ne_zero (hd j) (hd i))
  calc
    _ = (a j * den j) * den i * chartFactor h t (-1,e) i := by ac_rfl
    _ = num j * den i * chartFactor h t (-1,e) i := by rw [ha j]
    _ = num i * den j * chartFactor h t (-1,e) j := cross j
    _ = (a i * den i) * den j * chartFactor h t (-1,e) j := by rw [ha i]
    _ = _ := by ac_rfl
#print axioms sectionFrameRatio19
#print axioms sectionClear19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

