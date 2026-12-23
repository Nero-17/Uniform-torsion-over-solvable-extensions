import Q473Plus.Effect.ChartSectionSpace
import Q473Plus.Effect.BoxRegular

namespace Q473Plus.Effect
open Filter Payload
variable {K S J : Type} [Field K] [Field S] [Algebra K S]
  (A : J → Subalgebra K S) (h t : J → Sˣ)
  {d : ℕ} (z : Fin d → S) (u : S)

theorem chart_box871 (hu : u ∈ chartSpace A h t (1,0))
    (hz : ∀ i, u * z i ∈ chartSpace A h t (1,0))
    (m : ℕ) (a : Fin d → Fin (m / d + 1)) :
    u^m * ∏ i, z i ^ (a i).val ∈ chartSpace A h t (m,0) := by
  intro j
  have h₁ : u * (h j : S)^1 ∈ A j := by simpa [chartFactor] using hu j
  have h₂ (i : Fin d) : u * z i * (h j : S)^1 ∈ A j := by
    simpa [chartFactor] using hz i j
  have hb := box_regular (m := 1) (A j) z u (h j) h₁ h₂ (m/d) a
  rw [one_mul] at hb
  rw [pow_one] at h₁
  have hall := (A j).mul_mem ((A j).pow_mem h₁ (m%d)) hb
  rw [mul_pow, mul_mul_mul_comm, ← mul_assoc (u ^ (m % d)), ← pow_add, ← pow_add,
    Nat.mod_add_div] at hall
  simpa [chartFactor] using hall

variable [∀ m : ℕ, FiniteDimensional K (chartSpace A h t (m,0))]

theorem chart_rank871 (hu : u ∈ chartSpace A h t (1,0)) (hne : u ≠ 0)
    (hz : ∀ i, u * z i ∈ chartSpace A h t (1,0))
    (hi : AlgebraicIndependent K z) (m : ℕ) :
    (m/d+1)^d ≤ Module.finrank K (chartSpace A h t (m,0)) := by
  let v : (Fin d → Fin (m/d+1)) → chartSpace A h t (m,0) :=
    fun a => ⟨_, chart_box871 A h t z u hu hz m a⟩
  have hv : LinearIndependent K v := by
    apply LinearIndependent.of_comp (chartSpace A h t (m,0)).subtype
    exact box_scaled z hi (u^m) (pow_ne_zero _ hne) (m/d)
  simpa [Fintype.card_fun] using hv.fintype_card_le_finrank

theorem chart_growth871 (hd : 0 < d)
    (hu : u ∈ chartSpace A h t (1,0)) (hne : u ≠ 0)
    (hz : ∀ i, u * z i ∈ chartSpace A h t (1,0))
    (hi : AlgebraicIndependent K z) :
    0 < (1/(d : ℝ))^d ∧
    ∀ m : ℕ, (1/(d : ℝ))^d * (m : ℝ)^d ≤
      (Module.finrank K (chartSpace A h t (m,0)) : ℝ) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  refine ⟨by positivity, fun m => ?_⟩
  have hm : m ≤ (m/d+1)*d := by
    nlinarith [Nat.mod_add_div m d, Nat.mod_lt m hd]
  have hm' : (1/(d : ℝ)) * m ≤ ((m/d+1 : ℕ) : ℝ) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hd']
    exact_mod_cast hm
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hm' d).trans
    (by exact_mod_cast chart_rank871 A h t z u hu hne hz hi m)

theorem chart_eventual871 (hd : 0 < d)
    (hu : u ∈ chartSpace A h t (1,0)) (hne : u ≠ 0)
    (hz : ∀ i, u * z i ∈ chartSpace A h t (1,0))
    (hi : AlgebraicIndependent K z) :
    ∀ᶠ m : ℕ in atTop, (1/(d : ℝ))^d * (m : ℝ)^d ≤
      (Module.finrank K (chartSpace A h t (m,0)) : ℝ) :=
  Eventually.of_forall (chart_growth871 A h t z u hd hu hne hz hi).2

end Q473Plus.Effect
