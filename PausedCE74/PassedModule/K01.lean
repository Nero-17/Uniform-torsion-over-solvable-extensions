import Mathlib

namespace Audit.K01

theorem bracket_depths (d b C C' : ℕ)
    (hd : b + 1 + max C C' ≤ d) :
    2 * d + b + 1 ≤ 3 * d - C ∧ 2 * d + b + 1 ≤ 4 * d - C' := by
  omega

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem bracket_error_mem (r : R) (P B : Submodule R M)
    (d b n : ℕ) (hB : ∀ x ∈ P, r ^ (2 * d + b) • x ∈ B)
    (hn : 2 * d + b + 1 ≤ n) {e : M}
    (he : ∃ x ∈ P, e = r ^ n • x) :
    ∃ y ∈ B, e = r • y := by
  obtain ⟨x, hx, rfl⟩ := he
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨r ^ (2 * d + b) • (r ^ k • x), hB _ (P.smul_mem _ hx), ?_⟩
  rw [hk, pow_add r (2 * d + b + 1) k, pow_succ' r (2 * d + b)]
  simp only [mul_smul]

theorem both_errors_mod_bracket (r : R) (P B : Submodule R M)
    (d b C C' : ℕ) (hd : b + 1 + max C C' ≤ d)
    (hB : ∀ x ∈ P, r ^ (2 * d + b) • x ∈ B)
    {commErr prodErr : M}
    (hc : ∃ x ∈ P, commErr = r ^ (3 * d - C) • x)
    (hp : ∃ x ∈ P, prodErr = r ^ (4 * d - C') • x) :
    (∃ y ∈ B, commErr = r • y) ∧ (∃ y ∈ B, prodErr = r • y) := by
  obtain ⟨h₃, h₄⟩ := bracket_depths d b C C' hd
  exact ⟨bracket_error_mem r P B d b _ hB h₃ hc,
    bracket_error_mem r P B d b _ hB h₄ hp⟩

end Audit.K01
