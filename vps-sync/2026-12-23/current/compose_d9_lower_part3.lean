import Mathlib

namespace Q473.D9LowerPart3
open Submodule

def primes (P : ℕ → ℕ → ℕ) (g d : ℕ) :=
  (Finset.range (P g d + 1)).filter Nat.Prime

/-- W indexes the admissible A/K for the fixed g,d,h. All projections
below use exactly T w, the torsion over the height-h field of w. -/
theorem compose_d9_lower_part3 {W : Type*} (T : W → Type)
    [∀ w, AddCommGroup (T w)]
    (P : ℕ → ℕ → ℕ) (e : ℕ → ℕ → ℕ → ℕ → ℕ) (g d h : ℕ)
    (s09_2353b_1 : ∀ w, ∀ x : T w, ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 ∧
      n.primeFactors ⊆ primes P g d)
    (s09_2348_1 : ∀ w, ∀ p ∈ primes P g d, ∀ x : T w, ∀ k : ℕ,
      (p^k) • x = 0 → (p^e g d h p) • x = 0)
    (s09_2353c_1 : ∀ w, ∀ p ∈ primes P g d,
      Nonempty (torsionBy ℤ (T w) ((p : ℤ)^e g d h p) ↪ Fin (p^(2*g*e g d h p))))
    (s09_2353d_0 : ∀ (A : Type) [AddCommGroup A] (S : Finset ℕ) (r : ℕ → ℕ),
      (∀ x : A, ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 ∧ n.primeFactors ⊆ S) →
      (∀ p ∈ S, ∀ x : A, ∀ k : ℕ, (p^k) • x = 0 → (p^r p) • x = 0) →
      Nonempty (A ↪ ((p : S) → torsionBy ℤ A ((p.val : ℤ)^r p.val)))) :
    ∀ w, Finite (T w) ∧
      Nat.card (T w) ≤ ∏ p ∈ primes P g d, p^(2*g*e g d h p) := by
  classical
  intro w
  let S := primes P g d
  let size (p : ℕ) := p^(2*g*e g d h p)
  obtain ⟨decomp⟩ := s09_2353d_0 (T w) S (e g d h) (s09_2353b_1 w) (s09_2348_1 w)
  let coord (p : S) := Classical.choice (s09_2353c_1 w p.val p.property)
  let F : T w → ((p : S) → Fin (size p.val)) := fun x p => coord p (decomp x p)
  have inj : Function.Injective F := by
    intro x y eq
    apply decomp.injective
    funext p
    exact (coord p).injective (congrFun eq p)
  refine ⟨Finite.of_injective F inj, (Nat.card_le_card_of_injective F inj).trans_eq ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact Finset.prod_attach S size

end Q473.D9LowerPart3
