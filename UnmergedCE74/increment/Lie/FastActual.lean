import Q473Plus.Lie.FastGrowth

namespace Q473Plus.Lie.Grid.Model

/-- One detected coordinate works simultaneously at every derived depth. -/
theorem fast_actual_uniform_coordinate {p : ℕ} [Fact p.Prime] {M : Type}
    [AddCommGroup M] [Module ℤ_[p] M] [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M]
    (theory : ∀ r, Decomposition r) {d : ℕ} (rank : Module.finrank ℤ_[p] M ≤ d^2)
    (A : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] M) (φ : Fin d → M →ₗ[ℤ_[p]] ℤ_[p])
    (sk : ∀ u v, A u v = -A v u)
    (jac : ∀ u v w, A u (A v w) = A (A u v) w + A v (A u w))
    {b : ℕ} (det : ¬ ∀ j, ∀ y ∈ layer A ⊤ (d^2), (p : ℤ_[p])^b ∣ φ j y) :
    ∃ j, (∃ y ∈ layer A ⊤ (d^2), ¬ (p : ℤ_[p])^b ∣ φ j y) ∧
      ∀ h : ℕ, ∃ z ∈ layer A ⊤ h,
        ¬ (p : ℤ_[p])^(rankBound theory (d^2) * b * 2^h + 1) ∣ φ j z := by
  push Not at det
  obtain ⟨j,y,hy,hnz⟩ := det
  have pos : 0 < b := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, pow_zero] at hnz
    exact hnz (one_dvd _)
  refine ⟨j, ⟨y,hy,hnz⟩, ?_⟩
  intro h
  by_contra! deep
  have aux := rank_growth theory rank A (φ j) sk jac (b-1) h
    (rankBound theory (d^2) * b * 2^h + 1)
    ⟨y,hy,by rwa [Nat.sub_add_cancel pos]⟩ deep
  rw [Nat.sub_add_cancel pos] at aux
  rw [mul_right_comm (rankBound theory (d^2)) (2^h) b] at aux
  exact Nat.not_succ_le_self _ aux

end Q473Plus.Lie.Grid.Model
