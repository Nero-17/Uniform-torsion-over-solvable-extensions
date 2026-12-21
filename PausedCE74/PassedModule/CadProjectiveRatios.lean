import CadFrameBasisOpen

namespace Q473Plus.Cad

theorem projective_ratios2970 {K Ω W J : Type} [Field K] [Field Ω] [Algebra K Ω]
    (ρ : (Ω ≃ₐ[K] Ω) → W → W) (v : W → J → Ω)
    (nonzero : ∀ x, ∃ j, v x j ≠ 0)
    (separate : ∀ x y, ∀ a : Ω, a ≠ 0 → (∀ i, v x i = a * v y i) → x = y)
    (act : ∀ σ x, ∃ a : Ω, a ≠ 0 ∧ ∀ i, v (ρ σ x) i = a * σ (v x i)) :
    Function.Injective (fun x (ij : J × J) => v x ij.1 / v x ij.2) ∧
    ∀ σ x i j, v (ρ σ x) i / v (ρ σ x) j = σ (v x i / v x j) := by
  constructor
  · intro x y he
    obtain ⟨j,hj⟩ := nonzero x
    have hy : v y j ≠ 0 := by
      intro h
      have e := congrFun he (j,j)
      change v x j / v x j = v y j / v y j at e
      rw [div_self hj,h,zero_div] at e
      exact one_ne_zero e
    refine separate x y (v x j / v y j) (div_ne_zero hj hy) ?_
    intro i
    have e := congrFun he (i,j)
    change v x i / v x j = v y i / v y j at e
    rw [div_mul_eq_mul_div, eq_div_iff hy, mul_comm (v x j)]
    exact (div_eq_div_iff hj hy).mp e
  · intro σ x i j
    obtain ⟨a,ha,h⟩ := act σ x
    rw [h i,h j,map_div₀,mul_div_mul_left _ _ ha]

end Q473Plus.Cad
