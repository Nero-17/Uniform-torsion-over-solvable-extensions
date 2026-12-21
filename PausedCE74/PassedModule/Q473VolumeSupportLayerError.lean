import Q473VolumeSupportRetract
open Module
namespace Q473Plus.Cad
theorem volumeSupportLayerError {A V W Z J H : Type}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (F : J → Type) [∀ j, AddCommGroup (F j)] [∀ j, Module ℂ (F j)]
    (nextMap : A →ₗ[ℂ] V) [FiniteDimensional ℂ (LinearMap.range nextMap)]
    (t : LinearMap.range nextMap →ₗ[ℂ] W) (onto : Function.Surjective t) (d : ℕ)
    (principal : LinearMap.ker t →ₗ[ℂ] (Fin d → H))
    (r : LinearMap.ker principal →ₗ[ℂ] Z)
    (chart : ∀ j, V →ₗ[ℂ] F j) (bad : J → Prop)
    (separate : ∀ a : A, (∀ j, chart j (nextMap a) = 0) → nextMap a = 0)
    (off : ∀ j, ¬ bad j → ∀ x : LinearMap.ker principal, chart j x.val.val.val = 0)
    (onSupport : ∀ j, bad j → ∀ x : LinearMap.ker principal,
      r x = 0 → chart j x.val.val.val = 0)
    (m n : ℕ) (q C D : ℝ)
    (base : (finrank ℂ H : ℝ) ≤ q + C * (m : ℝ) ^ n)
    (small : (finrank ℂ Z : ℝ) ≤ D * (m : ℝ) ^ n) :
    (finrank ℂ (LinearMap.range nextMap) : ℝ) - finrank ℂ W ≤
      (d : ℝ) * q + ((d : ℝ) * C + D) * (m : ℝ) ^ n := by
  refine (volumeSupportRetractUpper F nextMap t onto d principal r chart bad separate off onSupport).trans ?_
  have h := mul_le_mul_of_nonneg_left base (Nat.cast_nonneg (α := ℝ) d)
  linarith only [h, small]

theorem volumeSupportLayerErrorSum (e N d m n : ℕ) (q : ℝ)
    (dim C D : ℕ → ℝ)
    (layer : ∀ j < min e N, dim (j+1) - dim j ≤
      (d : ℝ) * q + ((d : ℝ) * C j + D j) * (m : ℝ) ^ n) :
    dim (min e N) - dim 0 ≤
      (min e N : ℕ) * ((d : ℝ) * q) +
      (∑ j ∈ Finset.range (min e N), ((d : ℝ) * C j + D j)) * (m : ℝ) ^ n := by
  have h := Finset.sum_le_sum (s := Finset.range (min e N))
    (fun j hj => layer j (Finset.mem_range.mp hj))
  rw [Finset.sum_range_sub, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  rw [Finset.sum_mul]
  exact h

end Q473Plus.Cad

