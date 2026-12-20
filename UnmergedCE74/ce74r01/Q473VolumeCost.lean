import TowerVol24Join

open Module
namespace Q473Plus.Cad

/-- Simultaneous restriction on sections already vanishing to order j.
The target comprises the fixed ample twists after multiplication. -/
theorem q473_volume_restriction_cost
    {J : Type} [Fintype J] (m : ℕ)
    (S : ℕ → Type) [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
    [∀ j, FiniteDimensional ℂ (S j)]
    (B : J → Type) [∀ i, AddCommGroup (B i)] [∀ i, Module ℂ (B i)]
    [∀ i, FiniteDimensional ℂ (B i)]
    (res : ∀ j, j < m → S j →ₗ[ℂ] (∀ i, B i))
    (nextStep : ∀ j (h : j < m), LinearMap.ker (res j h) →ₗ[ℂ] S (j+1))
    (faithful : ∀ j h, Function.Injective (nextStep j h))
    {R : Type} [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ R]
    (extend : S m →ₗ[ℂ] R) (mono : Function.Injective extend) :
    finrank ℂ (S 0) ≤ finrank ℂ R + m * ∑ i, finrank ℂ (B i) := by
  classical
  have aux (j : ℕ) (hj : j ≤ m) :
      finrank ℂ (S 0) ≤ finrank ℂ (S j) + j * ∑ i, finrank ℂ (B i) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h : j < m := hj
      have hk := LinearMap.finrank_le_finrank_of_injective (nextStep j h) (faithful j h)
      have hr := (LinearMap.range (res j h)).finrank_le
      rw [Module.finrank_pi] at hr
      have he := (res j h).finrank_range_add_finrank_ker
      have hi := ih (Nat.le_of_lt h)
      rw [Nat.succ_mul]
      omega
  exact (aux m le_rfl).trans (Nat.add_le_add_right
    (LinearMap.finrank_le_finrank_of_injective extend mono) _)

end Q473Plus.Cad
