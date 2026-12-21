import Ext25

open scoped Pointwise
open MvPolynomial
namespace Cartier473

theorem sameDegreePower26 {σ R : Type*} [CommSemiring R]
    (g : Set (MvPolynomial σ R)) (D n : ℕ)
    (hd : ∀ p ∈ g, p.IsHomogeneous D) :
    ∀ p ∈ g ^ n, p.IsHomogeneous (n * D) := by
  induction n with
  | zero =>
    intro p hp
    rw [pow_zero] at hp
    have e : p = 1 := hp
    rw [e, Nat.zero_mul]
    exact isHomogeneous_one σ R
  | succ n ih =>
    intro p hp
    rw [pow_succ] at hp
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hp
    rw [Nat.succ_mul]
    exact (ih a ha).mul (hd b hb)

theorem divisorPower26 {σ R : Type*} [CommSemiring R]
    (g : Finset (MvPolynomial σ R)) (D N : ℕ)
    (hd : ∀ p ∈ g, p.IsHomogeneous D) :
    ∀ p ∈ (g : Set (MvPolynomial σ R)) ^ (2 * N),
      p.IsHomogeneous (2 * N * D) ∧ p.totalDegree ≤ 2 * N * D := by
  intro p hp
  have h := sameDegreePower26 (g : Set (MvPolynomial σ R)) D (2 * N)
    (fun q hq => hd q hq) p hp
  refine ⟨h, ?_⟩
  by_cases hz : p = 0
  · simp [hz]
  · exact (h.totalDegree hz).le

end Cartier473
