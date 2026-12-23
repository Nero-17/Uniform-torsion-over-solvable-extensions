import Mathlib

namespace Q473.Surface691

variable {R V L : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup L] [Module R L]

private theorem depth {M : Type*} [AddCommGroup M] [Module R M]
    (p : R) (A : Submodule R M) (z : M) (a b c : ℕ)
    (hz : p ^ a • z ∈ A) (h : a + b ≤ c) :
    ∃ w ∈ A, p ^ c • z = p ^ b • w := by
  refine ⟨p ^ (c - (a + b)) • (p ^ a • z), A.smul_mem _ hz, ?_⟩
  rw [smul_smul (p ^ (c - (a + b))) (p ^ a) z, smul_smul, ← pow_add, ← pow_add]
  rw [show b + (c - (a + b) + a) = c by omega]

theorem uniform_bounds (p : R) (F : Submodule R L) (G : ℕ → Submodule R L)
    (P : Submodule R V) (act : L →ₗ[R] V →ₗ[R] V)
    (br : L →ₗ[R] L →ₗ[R] L) (m r N : ℕ)
    (lower : ∀ x ∈ F, p ^ m • x ∈ G N)
    (upper : G (2 * N) ≤ F)
    (full : ∀ v : V, p ^ (2 * m) • v ∈ P)
    (double : ∀ x ∈ G N, ∀ y ∈ G N, br x y ∈ G (2 * N))
    (hr : 2 * m + 12 ≤ r) (hn : 1 ≤ N) :
    (∀ x ∈ G N, ∀ v ∈ P, ∃ w ∈ P, act (p ^ (r*N) • x) v = p ^ 2 • w) ∧
    (∀ x ∈ G N, ∀ y ∈ G N, ∃ z ∈ G N,
      br (p ^ (r*N) • x) (p ^ (r*N) • y) = p ^ 12 • (p ^ (r*N) • z)) := by
  have h : r ≤ r * N := by simpa using Nat.mul_le_mul_left r hn
  constructor
  · intro x _ v _
    simp only [map_smul, LinearMap.smul_apply]
    exact depth p P (act x v) (2*m) 2 (r*N) (full _) (by omega)
  · intro x hx y hy
    obtain ⟨z, hz, eq⟩ := depth p (G N) (br x y) m 12 (r*N)
      (lower _ (upper (double x hx y hy))) (by omega)
    refine ⟨z, hz, ?_⟩
    simp only [map_smul, LinearMap.smul_apply]
    rw [eq, smul_comm (p ^ (r*N)) (p ^ 12) z]

end Q473.Surface691
