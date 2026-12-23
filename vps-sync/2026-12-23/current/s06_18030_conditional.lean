import Mathlib

theorem smithTateBound18030 {ι Q : Type*} [Fintype ι] [AddCommGroup Q]
    (ℓ D C : ℕ) (hℓ : ℓ.Prime) (hD : 0 < D) (hC : D ≤ C)
    (d : ι → ℕ) (smith : D = ∏ i, d i)
    (comparison : ∀ n : ℕ, (∀ i, ℓ ^ ((d i).factorization ℓ) ∣ ℓ ^ n) →
      ∀ x : Q, (ℓ ^ n) • x = 0) :
    D.factorization ℓ ≤ Nat.log ℓ C ∧
    (∀ i, (d i).factorization ℓ ≤ Nat.log ℓ C) ∧
    ∀ x : Q, (ℓ ^ Nat.log ℓ C) • x = 0 := by
  have bound (m : ℕ) (hm : m ∣ D) : m.factorization ℓ ≤ Nat.log ℓ C := by
    apply Nat.le_log_of_pow_le hℓ.one_lt
    have hd : ℓ ^ (m.factorization ℓ) ∣ m := by
      exact Nat.ordProj_dvd m ℓ
    exact (Nat.le_of_dvd hD (dvd_trans hd hm)).trans hC
  have diag (i : ι) : (d i).factorization ℓ ≤ Nat.log ℓ C := by
    apply bound
    rw [smith]
    exact Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  exact ⟨bound D (dvd_refl D), diag, comparison _ (fun i => pow_dvd_pow ℓ (diag i))⟩
