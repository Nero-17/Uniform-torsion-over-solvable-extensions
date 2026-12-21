import Ext24

open scoped Pointwise
open MvPolynomial
namespace Cartier473

theorem homogeneousWitness25 {σ R : Type*} [CommSemiring R]
    (g : Set (MvPolynomial σ R)) (D n : ℕ)
    (hd : ∀ p ∈ g, ∃ d ≤ D, p.IsHomogeneous d) :
    ∀ p ∈ g ^ n, ∃ d ≤ n * D, p.IsHomogeneous d := by
  induction n with
  | zero =>
    intro p hp
    rw [pow_zero] at hp
    have e : p = 1 := hp
    subst p
    exact ⟨0, Nat.zero_le _, isHomogeneous_one σ R⟩
  | succ n ih =>
    intro p hp
    rw [pow_succ] at hp
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hp
    obtain ⟨r, hr, h₁⟩ := ih a ha
    obtain ⟨s, hs, h₂⟩ := hd b hb
    exact ⟨r + s, by rw [Nat.succ_mul]; exact Nat.add_le_add hr hs, h₁.mul h₂⟩

end Cartier473
