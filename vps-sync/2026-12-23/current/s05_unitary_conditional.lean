import Mathlib

namespace Q473.CE74.Unitary1426

variable {R : Type*} [Ring R] [StarRing R]

theorem collision (P Q f U : R) (hu : P * U = 1)
    (hf : star f * star Q * Q * f = star P * P) :
    star (Q * f * U) * (Q * f * U) = 1 := by
  calc
    _ = star U * (star f * star Q * Q * f) * U := by
      simp only [star_mul, mul_assoc]
    _ = star (P * U) * (P * U) := by
      rw [hf, star_mul]
      simp only [mul_assoc]
    _ = 1 := by rw [hu, star_one, one_mul]

theorem clear (E : Subring R) (p q : ℕ) (Q f U : R)
    (hq : q • Q ∈ E) (hf : f ∈ E) (hp : p • U ∈ E) :
    (p * q) • (Q * f * U) ∈ E := by
  have h := E.mul_mem (E.mul_mem hq hf) hp
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, ← mul_smul] at h
  exact h

theorem trace_norm {V S : Type*} [MulAction R V]
    (pair : V → V → S) (tr : S → ℝ)
    (adj : ∀ (g : R) (x y : V), pair (g • x) y = pair x (star g • y))
    (G : R) (hg : star G * G = 1) (x : V) :
    tr (pair (G • x) (G • x)) = tr (pair x x) := by
  rw [adj, ← mul_smul, hg, one_smul]

end Q473.CE74.Unitary1426
