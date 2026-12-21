import Mathlib

open scoped Pointwise
open MvPolynomial
namespace Cartier473

theorem productDegree24 {σ R : Type*} [CommSemiring R]
    (g : Set (MvPolynomial σ R)) (D n : ℕ)
    (hd : ∀ p ∈ g, p.totalDegree ≤ D) :
    ∀ p ∈ g ^ n, p.totalDegree ≤ n * D := by
  induction n with
  | zero =>
    intro p hp
    rw [pow_zero] at hp
    have e : p = 1 := hp
    subst p
    simp
  | succ n ih =>
    intro p hp
    rw [pow_succ] at hp
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hp
    rw [Nat.succ_mul]
    exact (MvPolynomial.totalDegree_mul a b).trans
      (Nat.add_le_add (ih a ha) (hd b hb))

end Cartier473
