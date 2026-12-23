import Mathlib

namespace Q473.Approx2215

/-- The rank indexes the whole system at the fixed depth m². -/
def Lifts {σ I : Type} (F : I → MvPolynomial σ ℤ) (A t : ℕ) : Prop :=
  ∀ (p : ℕ) [hp : Fact p.Prime] (x : σ → PadicInt p),
    (∀ i, (p : PadicInt p) ^ (A * t) ∣ MvPolynomial.eval₂
      (Int.castRingHom (PadicInt p)) x (F i)) →
    ∃ y : σ → PadicInt p, (∀ i, MvPolynomial.eval₂
      (Int.castRingHom (PadicInt p)) y (F i) = 0) ∧
      ∀ s, (p : PadicInt p) ^ t ∣ x s - y s

theorem uniform (m : ℕ) {σ I : Fin (m^2 + 1) → Type}
    [∀ r, Fintype (σ r)] [∀ r, Fintype (I r)]
    (F : ∀ r, I r → MvPolynomial (σ r) ℤ)
    (approx : ∀ r, ∃ a : ℕ, 1 ≤ a ∧ ∀ t : ℕ, 1 ≤ t → Lifts (F r) a t) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ r n, 2 ≤ n →
      Lifts (F r) A (n + (2 * m^2 + 12)) := by
  choose a ha using approx
  let A := Finset.univ.sup a
  have bound (r) : a r ≤ A :=
    Finset.le_sup (f := a) (Finset.mem_univ r)
  refine ⟨A, (ha 0).1.trans (bound 0), ?_⟩
  intro r n hn p hp x hx
  apply (ha r).2 (n + (2 * m^2 + 12)) (by omega) p x
  intro i
  exact dvd_trans (pow_dvd_pow _ (Nat.mul_le_mul_right _ (bound r))) (hx i)

end Q473.Approx2215
