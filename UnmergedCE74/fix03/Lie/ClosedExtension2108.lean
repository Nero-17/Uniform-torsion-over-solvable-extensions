import GenericActual

namespace Q473Plus.Lie.Grid
open Greenberg Q473Plus.Effect.Atlas MvPolynomial

theorem integral_test_close_2108 {σ R : Type} [CommRing R]
    {p : ℕ} [Fact p.Prime] (φ : ℤ_[p] →+* R) {x y : σ → ℤ_[p]} {n : ℕ}
    (near : ∀ i, (p : ℤ_[p])^n ∣ y i - x i) (g : MvPolynomial σ R) :
    (p : R)^n ∣ eval (φ ∘ y) g - eval (φ ∘ x) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add g h hg hh =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hg hh
  | mul_X g j hg =>
    have hj := map_dvd φ (near j)
    rw [map_pow, map_natCast, map_sub] at hj
    rw [map_mul, map_mul, eval_X, eval_X]
    change (p : R)^n ∣ eval (φ ∘ y) g * φ (y j) - eval (φ ∘ x) g * φ (x j)
    rw [show eval (φ ∘ y) g * φ (y j) - eval (φ ∘ x) g * φ (x j) =
      (eval (φ ∘ y) g - eval (φ ∘ x) g) * φ (y j) +
      eval (φ ∘ x) g * (φ (y j) - φ (x j)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hg _) (dvd_mul_of_dvd_right hj _)

/-- The child selects the coefficient ring together with the witnesses.
Tests are integral after clearing the two witness denominators. -/
theorem closed_extension_2108
    {σ : Type} [Fintype σ] [DecidableEq σ] [Encodable σ]
    (F : List (Formula ℤ σ)) (q : Formula ℤ σ) (f : MvPolynomial σ ℤ)
    {p : ℕ} [Fact p.Prime] (x : σ → ℤ_[p]) {c t : ℕ} (hc : 0 < c)
    (hx : ∀ a ∈ F, valueAt x a = 0)
    (hq : (p : ℤ_[p])^(20 * greenbergPrecision (q :: F) * c * (t+1)) ∣ valueAt x q)
    (hf : ¬ (p : ℤ_[p])^(t+1) ∣ intEval x f)
    {W : Type*} {ι : Type} (R : W → Type) [∀ w, CommRing (R w)]
    (φ : ∀ w, ℤ_[p] →+* R w) (test : ∀ w, ℕ → ι → MvPolynomial σ (R w))
    (bounds : W → ℕ → Prop)
    (child : ∀ y : σ → ℤ_[p], valueAt y q = 0 → (∀ a ∈ F, valueAt y a = 0) →
      (¬ (p : ℤ_[p])^(t+1) ∣ intEval y f) →
      ∃ w s, s ≤ c*(t+1) ∧ bounds w s ∧
        ∀ i, (p : R w)^(10*s + 2*s) ∣ eval (φ w ∘ y) (test w s i)) :
    ∃ w s, s ≤ c*(t+1) ∧ bounds w s ∧
      ∀ i, (p : R w)^(10*s + 2*s) ∣ eval (φ w ∘ x) (test w s i) := by
  obtain ⟨y, near, hq', hy, _, hf'⟩ :=
    approximate_closed_component F q f x hc hx hq hf
  obtain ⟨w, s, hs, hb, he⟩ := child y hq' hy hf'
  refine ⟨w, s, hs, hb, fun i => ?_⟩
  have le : 10*s + 2*s ≤ 20*c*(t+1) := by
    rw [Nat.mul_assoc 20 c (t+1)]
    omega
  have hd := (pow_dvd_pow (p : R w) le).trans
    (integral_test_close_2108 (φ w) near (test w s i))
  simpa using dvd_sub (he i) hd

end Q473Plus.Lie.Grid
