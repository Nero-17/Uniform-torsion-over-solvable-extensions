import Q473Plus.Effect.DivisionField

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Variety Q473.ModelBridge Q473.PrimeBridge

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)

theorem division_two_kernel_difference {n : ℕ}
    (σ : A.Points ≃+ A.Points)
    (fix : ∀ x : ↥(division A.Points (2^n)), σ x.val = x.val)
    (x : ↥(division A.Points (2^(n+1)))) :
    (2 : ℕ) • (σ x.val - x.val) = 0 := by
  have h : (2^n : ℕ) • ((2 : ℕ) • x.val) = 0 := by
    rw [← mul_smul, ← pow_succ]
    exact x.property
  rw [smul_sub, ← map_nsmul, sub_eq_zero]
  exact fix ⟨_, h⟩

theorem division_two_kernel_elementary {n : ℕ} (hn : 0 < n)
    (σ τ : A.Points ≃+ A.Points)
    (hs : ∀ x : ↥(division A.Points (2^n)), σ x.val = x.val)
    (ht : ∀ x : ↥(division A.Points (2^n)), τ x.val = x.val)
    (x : ↥(division A.Points (2^(n+1)))) :
    σ (σ x.val) = x.val ∧ σ (τ x.val) = τ (σ x.val) := by
  have lower (y : A.Points) (hy : (2 : ℕ) • y = 0) : (2^n : ℕ) • y = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [pow_succ, mul_smul, hy, smul_zero]
  have ds := division_two_kernel_difference A σ hs x
  have dt := division_two_kernel_difference A τ ht x
  have ss : σ (σ x.val - x.val) = σ x.val - x.val := hs ⟨_, lower _ ds⟩
  have st : σ (τ x.val - x.val) = τ x.val - x.val := hs ⟨_, lower _ dt⟩
  have ts : τ (σ x.val - x.val) = σ x.val - x.val := ht ⟨_, lower _ ds⟩
  rw [map_sub] at ss st ts
  rw [two_nsmul] at ds
  constructor
  · calc
      σ (σ x.val) = (σ (σ x.val) - σ x.val) + σ x.val := (sub_add_cancel _ _).symm
      _ = (σ x.val - x.val) + (σ x.val - x.val) + x.val := by rw [ss]; abel
      _ = x.val := by rw [ds, zero_add]
  · calc
      σ (τ x.val) = (σ (τ x.val) - σ x.val) + σ x.val := (sub_add_cancel _ _).symm
      _ = (τ (σ x.val) - τ x.val) + τ x.val := by rw [st, ts]; abel
      _ = τ (σ x.val) := sub_add_cancel _ _

end Q473Plus.Effect.RankTables
