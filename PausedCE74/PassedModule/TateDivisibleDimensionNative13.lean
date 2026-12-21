import TateFrameDimensionNative13
namespace Q473Plus.Lie.Grid.Model

variable {G V A : Type*} [Group G] [AddCommGroup V] [Module ℤ_[3] V] [AddCommGroup A]
    {d : ℕ}

theorem tate_divisible_dimension_native13
    (b : Module.Basis (Fin d) ℤ_[3] V)
    (τ : G →* (Matrix (Fin d) (Fin d) ℤ_[3])ˣ)
    (σ : G → V →ₗ[ℤ_[3]] V)
    (basis : ∀ g j i, (τ g).val i j = b.repr (σ g (b j)) i)
    (π : ℕ → V →+ A)
    (step : ∀ v n, (3 : ℕ) • π (n+1) v = π n v)
    (sep : ∀ v w, (∀ n, π n v = π n w) → v = w)
    (lift : ∀ x : ℕ → A, (∀ n, (3 : ℕ)^(n+1) • x n = 0) →
      (∀ n, (3 : ℕ) • x (n+1) = x n) → ∃ w, ∀ n, π n w = x n)
    (ρ : G → AddMonoid.End A)
    (project : ∀ h n v, π n (σ h v) = ρ h (π n v))
    (T : ℕ → AddSubgroup A) (tors : ∀ n x, x ∈ T n ↔ (3^n : ℕ) • x = 0)
    (torsion : ∀ v, π 0 v ∈ T 1)
    (divisible : Function.Surjective (fun x : A => (3 : ℕ) • x))
    (f : (Fin d → ZMod 3) ≃ ↥(T 1))
    (g : G) (fin : IsOfFinOrder g) (fixed : ∀ x, ρ g (f x).val = (f x).val)
    (B : AddSubgroup A)
    [Finite (↥(ρ g - 1).ker ⧸ B.comap (ρ g - 1).ker.subtype)]
    [∀ n, Fintype ↥(T n)] [∀ n, Fintype ↥(T n ⊓ B)]
    {a r : ℕ} (size : ∀ n, Fintype.card ↥(T n) = 3^(2*a*n))
    (small : ∀ n, Fintype.card ↥(T n ⊓ B) = 3^(2*r*n)) : a ≤ r := by
  classical
  have onto (n : ℕ) (a : T (n+1)) : ∃ v, π n v = a.val := by
    have choose_pre (x : A) : ∃ y, (3 : ℕ) • y = x := divisible x
    choose f hf using choose_pre
    let x : ℕ → A := fun k =>
      if k < n then (3^(n-k) : ℕ) • a.val else f^[k-n] a.val
    have down (k : ℕ) (hk : k ≤ n) : x k = (3^(n-k) : ℕ) • a.val := by
      rcases hk.eq_or_lt with h | h
      · subst k
        simp [x]
      · simp [x,h]
    have up (k : ℕ) (hk : n ≤ k) : x k = f^[k-n] a.val := by
      simp [x, not_lt.mpr hk]
    have next_step (j : ℕ) : (3 : ℕ) • x (j+1) = x j := by
      by_cases hj : j < n
      · rw [down (j+1) (by omega), down j (by omega), ← mul_smul, ← pow_succ',
          show n-(j+1)+1 = n-j by omega]
      · rw [up (j+1) (by omega), up j (by omega),
          show j+1-n = (j-n)+1 by omega, Function.iterate_succ_apply']
        exact hf _
    have level (k : ℕ) : (3 : ℕ)^(k+1) • x k = 0 := by
      induction k with
      | zero =>
        rw [down 0 (Nat.zero_le n), ← mul_smul, ← pow_add,
          show 0+1+(n-0) = n+1 by omega]
        exact (tors _ _).mp a.property
      | succ k ih =>
        rw [pow_succ, mul_smul, next_step]
        exact ih
    obtain ⟨v,hv⟩ := lift x level next_step
    refine ⟨v, ?_⟩
    rw [hv, down n le_rfl]
    simp
  exact tate_frame_dimension_native13 b τ σ basis π step sep lift ρ project T tors
    torsion onto f g fin fixed B size small

end Q473Plus.Lie.Grid.Model
