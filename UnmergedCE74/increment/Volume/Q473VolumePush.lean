import TowerVol24Descent

open Module
namespace Q473Plus.Cad

/-- The two twists may have different restriction spaces. Both estimates
use the same finite cover, degree and untwisted space of sections. -/
theorem volume_push_twist_error
    {D H Sec Plus MinusBoundary PlusBoundary : Type} [Fintype D]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    [AddCommGroup Sec] [Module ℂ Sec] [FiniteDimensional ℂ Sec]
    [AddCommGroup Plus] [Module ℂ Plus] [FiniteDimensional ℂ Plus]
    [AddCommGroup MinusBoundary] [Module ℂ MinusBoundary] [FiniteDimensional ℂ MinusBoundary]
    [AddCommGroup PlusBoundary] [Module ℂ PlusBoundary] [FiniteDimensional ℂ PlusBoundary]
    (cut : H →ₗ[ℂ] MinusBoundary)
    (left : (D → LinearMap.ker cut) →ₗ[ℂ] Sec) (hl : Function.Injective left)
    (right : Sec →ₗ[ℂ] (D → Plus)) (hr : Function.Injective right)
    (restrict : Plus →ₗ[ℂ] PlusBoundary)
    (cancel : LinearMap.ker restrict →ₗ[ℂ] H) (hc : Function.Injective cancel)
    (bound : ℝ) (hm : (finrank ℂ MinusBoundary : ℝ) ≤ bound)
    (hp : (finrank ℂ PlusBoundary : ℝ) ≤ bound) :
    |(finrank ℂ Sec : ℝ) - (Fintype.card D : ℝ) * finrank ℂ H| ≤
      (Fintype.card D : ℝ) * bound := by
  classical
  have hleft : Fintype.card D * finrank ℂ (LinearMap.ker cut) ≤ finrank ℂ Sec := by
    simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] using LinearMap.finrank_le_finrank_of_injective hl
  have low : Fintype.card D * finrank ℂ H ≤
      finrank ℂ Sec + Fintype.card D * finrank ℂ MinusBoundary := by
    calc
      _ = Fintype.card D * finrank ℂ (LinearMap.ker cut) +
          Fintype.card D * finrank ℂ (LinearMap.range cut) := by
            rw [← Nat.mul_add, Nat.add_comm, cut.finrank_range_add_finrank_ker]
      _ ≤ _ := Nat.add_le_add hleft (Nat.mul_le_mul_left _ (Submodule.finrank_le _))
  have low' : (Fintype.card D : ℝ) * finrank ℂ H ≤
      (finrank ℂ Sec : ℝ) + (Fintype.card D : ℝ) * finrank ℂ MinusBoundary := by
    exact_mod_cast low
  have high : (finrank ℂ Sec : ℝ) ≤
      (Fintype.card D : ℝ) * ((finrank ℂ H : ℝ) + finrank ℂ PlusBoundary) := by
    exact_mod_cast tower_vol24_descent right hr restrict cancel hc
  rw [mul_add] at high
  have hd : 0 ≤ (Fintype.card D : ℝ) := by positivity
  exact abs_le.mpr ⟨by linarith only [low', mul_le_mul_of_nonneg_left hm hd],
    by linarith only [high, mul_le_mul_of_nonneg_left hp hd]⟩

#print axioms volume_push_twist_error
end Q473Plus.Cad
