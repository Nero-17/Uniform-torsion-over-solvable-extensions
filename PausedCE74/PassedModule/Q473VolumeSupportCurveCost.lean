import Q473VolumeSupportMarkedCost
open Module
namespace Q473Plus.Cad
theorem volumeSupportCurveCost {I A : Type} (marked : Finset I)
    [AddCommGroup A] [Module ℂ A] (e d : I → ℕ) (m : ℕ) (q : ℝ)
    (V : ↥marked → ℕ → Type)
    [∀ i j, AddCommGroup (V i j)] [∀ i j, Module ℂ (V i j)]
    [∀ i j, FiniteDimensional ℂ (V i j)]
    (res : ∀ i : ↥marked, A →ₗ[ℂ] V i (e i.val))
    (empty : ∀ i, finrank ℂ (V i 0) = 0)
    (layer : ∀ i : ↥marked, ∀ j < e i.val,
      (finrank ℂ (V i (j+1)) : ℝ) - finrank ℂ (V i j) ≤
      (d i.val : ℝ) * q)
    (W : ℕ → Type) [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    [∀ j, FiniteDimensional ℂ (W j)]
    (step : ∀ j < m, ∃ restrict : W j →ₗ[ℂ] LinearMap.range (LinearMap.pi res),
      Nonempty ((LinearMap.ker restrict) ≃ₗ[ℂ] W (j+1))) :
    ((finrank ℂ (W 0) - finrank ℂ (W m) : ℕ) : ℝ) ≤
      (m : ℝ) * (((∑ i ∈ marked, e i * d i : ℕ) : ℝ) * q) := by
  have h := volumeSupportMarkedCost marked e d m 0 q V res (fun _ _ => 0)
    (fun _ _ => 0) empty (by simpa only [mul_zero, zero_add, zero_mul, add_zero] using layer) W step
  simpa only [mul_zero, zero_add, zero_mul, add_zero, Finset.sum_const_zero] using h
#print axioms volumeSupportCurveCost
end Q473Plus.Cad
