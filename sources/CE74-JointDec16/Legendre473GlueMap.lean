import Legendre473GlueBase

noncomputable section
namespace Q473.Legendre473
open MvPolynomial

private def substitution (b : Bool) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Overlap b :=
  aeval ![invX b, oy b * invX b ^ 2]

private theorem substitution_zero (b : Bool) : substitution b (equation (!b)) = 0 := by
  have h := congrArg (algebraMap (Chart b) (Overlap b)) (chart_equation b)
  cases b
  · simp only [equation, Bool.false_eq_true, ↓reduceIte, map_sub, map_mul, map_pow,
      map_one, map_ofNat, map_zero, sub_eq_zero] at h
    change oy false ^ 2 = ox false * (ox false - 1) * (ox false - 3) at h
    simp [substitution, equation, sub_eq_zero]
    rw [mul_pow, h]
    calc
      _ = (ox false * invX false) * invX false *
          (ox false * invX false - invX false) *
          (ox false * invX false - 3 * invX false) := by ring
      _ = _ := by rw [ox_invX, one_mul]
  · simp only [equation, ↓reduceIte, map_sub, map_mul, map_pow, map_one, map_ofNat,
      map_zero, sub_eq_zero] at h
    change oy true ^ 2 = ox true * (1 - ox true) * (1 - 3 * ox true) at h
    simp [substitution, equation, sub_eq_zero]
    rw [mul_pow, h]
    calc
      _ = (ox true * invX true) * invX true *
          (invX true - ox true * invX true) *
          (invX true - 3 * (ox true * invX true)) := by ring
      _ = _ := by rw [ox_invX, one_mul, mul_one]

def chartTransition (b : Bool) : Chart (!b) →ₐ[ℚ] Overlap b :=
  Ideal.Quotient.liftₐ _ (substitution b) (by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul, substitution_zero, zero_mul])

theorem chartTransition_X (b : Bool) : chartTransition b (x (!b)) = invX b := by
  change substitution b (X 0) = _
  simp [substitution]

theorem chartTransition_Y (b : Bool) : chartTransition b (y (!b)) = oy b * invX b ^ 2 := by
  change substitution b (X 1) = _
  simp [substitution]

private theorem transition_unit (b : Bool) : IsUnit (chartTransition b (x (!b))) := by
  rw [chartTransition_X]
  exact ⟨⟨invX b, ox b, by rw [mul_comm, ox_invX], ox_invX b⟩, rfl⟩

def overlapMap (b : Bool) : Overlap (!b) →ₐ[ℚ] Overlap b :=
  IsLocalization.Away.liftAlgHom (x (!b)) (transition_unit b)

theorem overlapMap_X (b : Bool) : overlapMap b (ox (!b)) = invX b := by
  rw [overlapMap, ox, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  exact chartTransition_X b

theorem overlapMap_Y (b : Bool) : overlapMap b (oy (!b)) = oy b * invX b ^ 2 := by
  rw [overlapMap, oy, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  exact chartTransition_Y b

end Q473.Legendre473
