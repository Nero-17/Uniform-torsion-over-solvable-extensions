import Q473Plus.Lie.RankGrowth
import Q473Plus.Lie.WhiteheadReference

namespace Q473Plus.Lie.Grid.Model

variable {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M]
  [Module ℤ_[p] M] [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M]

theorem exists_layer_not_dvd_of_references
    (levi : LeviReference) (white : WhiteheadReference)
    {N : ℕ} (rank : Module.finrank ℤ_[p] M ≤ N)
    (A : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] M) (φ : M →ₗ[ℤ_[p]] ℤ_[p])
    (sk : ∀ u v, A u v = -A v u)
    (jac : ∀ u v w, A u (A v w) = A (A u v) w + A v (A u w))
    (t m : ℕ)
    (det : ∃ y ∈ layer A ⊤ N, ¬ (p : ℤ_[p]) ^ (t + 1) ∣ φ y) :
    ∃ y ∈ layer A ⊤ m, ¬ (p : ℤ_[p]) ^
      (rankBound (decomposition_of_references levi white) N * 2 ^ m * (t + 1) + 1) ∣ φ y := by
  by_contra h
  have deep : ∀ y ∈ layer A ⊤ m, (p : ℤ_[p]) ^
      (rankBound (decomposition_of_references levi white) N * 2 ^ m * (t + 1) + 1) ∣ φ y := by
    intro y hy
    exact Classical.byContradiction fun hn => h ⟨y, hy, hn⟩
  exact Nat.not_succ_le_self _ (rank_growth
    (decomposition_of_references levi white) rank A φ sk jac t m _ det deep)

end Q473Plus.Lie.Grid.Model
