import TowerLie8
import TowerTorsion9

namespace Q473Plus.Lie.Grid.Model

/-- A point fixed modulo p^k forces divisibility on every balanced word.
The test functional and the detecting layer element may vary with the point. -/
theorem towerDepthOfWords {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M]
    [Module ℤ_[p] M] [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M]
    (theory : ∀ r, Decomposition r) {N : ℕ} (rank : Module.finrank ℤ_[p] M ≤ N)
    (A : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] M)
    (sk : ∀ u v, A u v = -A v u)
    (jac : ∀ u v w, A u (A v w) = A (A u v) w + A v (A u w))
    (t h : ℕ) {T : Type*} [AddCommGroup T]
    (test : ∀ k : ℕ, ∀ x : T, addOrderOf x = p^k →
      ∃ φ : M →ₗ[ℤ_[p]] ℤ_[p],
        (∃ y ∈ layer A ⊤ N, ¬ (p : ℤ_[p])^(t+1) ∣ φ y) ∧
        ∀ y ∈ towerWords A h, (p : ℤ_[p])^k ∣ φ y)
    (k : ℕ) (x : T) (hx : addOrderOf x = p^k) :
    k ≤ rankBound theory N * 2^h * (t+1) := by
  obtain ⟨φ, det, fixed⟩ := test k x hx
  obtain ⟨y, hy, bad⟩ := towerWord_detector theory rank A φ sk jac t det h
  exact le_of_not_gt fun hk => bad (dvd_trans (pow_dvd_pow _ hk) (fixed y hy))

end Q473Plus.Lie.Grid.Model
