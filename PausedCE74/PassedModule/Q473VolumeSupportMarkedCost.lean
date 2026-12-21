import Q473VolumeSupportMarkedRank
open Module
namespace Q473Plus.Cad
theorem volumeSupportMarkedCost {I A : Type} (marked : Finset I)
    [AddCommGroup A] [Module ℂ A] (e d : I → ℕ) (m n : ℕ) (q : ℝ)
    (V : ↥marked → ℕ → Type)
    [∀ i j, AddCommGroup (V i j)] [∀ i j, Module ℂ (V i j)]
    [∀ i j, FiniteDimensional ℂ (V i j)]
    (res : ∀ i : ↥marked, A →ₗ[ℂ] V i (e i.val))
    (C D : ↥marked → ℕ → ℝ) (empty : ∀ i, finrank ℂ (V i 0) = 0)
    (layer : ∀ i : ↥marked, ∀ j < e i.val,
      (finrank ℂ (V i (j+1)) : ℝ) - finrank ℂ (V i j) ≤
      (d i.val : ℝ) * q + ((d i.val : ℝ) * C i j + D i j) * (m : ℝ) ^ n)
    (W : ℕ → Type) [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    [∀ j, FiniteDimensional ℂ (W j)]
    (step : ∀ j < m, ∃ restrict : W j →ₗ[ℂ] LinearMap.range (LinearMap.pi res),
      Nonempty ((LinearMap.ker restrict) ≃ₗ[ℂ] W (j+1))) :
    ((finrank ℂ (W 0) - finrank ℂ (W m) : ℕ) : ℝ) ≤
      (m : ℝ) * (((∑ i ∈ marked, e i * d i : ℕ) : ℝ) * q +
        (∑ i : ↥marked, ∑ j ∈ Finset.range (e i.val),
          ((d i.val : ℝ) * C i j + D i j)) * (m : ℝ) ^ n) := by
  let rank := finrank ℂ (LinearMap.range (LinearMap.pi res))
  have bound : ∀ t ≤ m, finrank ℂ (W 0) ≤ finrank ℂ (W t) + t * rank := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      obtain ⟨restrict, ⟨eqv⟩⟩ := step t ht
      have prev := ih (Nat.le_of_succ_le ht)
      have dim := restrict.finrank_range_add_finrank_ker
      rw [eqv.finrank_eq] at dim
      have hr : finrank ℂ (LinearMap.range restrict) ≤ rank := (LinearMap.range restrict).finrank_le
      rw [Nat.succ_mul]
      omega
  have cost : finrank ℂ (W 0) - finrank ℂ (W m) ≤ m * rank := by
    have h := bound m le_rfl
    omega
  have cost' : ((finrank ℂ (W 0) - finrank ℂ (W m) : ℕ) : ℝ) ≤
      (m : ℝ) * rank := by exact_mod_cast cost
  exact cost'.trans (mul_le_mul_of_nonneg_left
    (volumeSupportMarkedRank marked e d m n q V res C D empty layer) (Nat.cast_nonneg _))
#print axioms volumeSupportMarkedCost
end Q473Plus.Cad
